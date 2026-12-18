import T22.SplitStarOrient

/-! It suffices to give 25−n certified vertices of degree four.
The actual two common neighbors of the subdivided edge must include
one of them. At saturation the checker takes just one orientation. -/
noncomputable section
namespace T22.Split.Stars
open Layers Finset T22.Rank.Labels

variable {G : AdjTable} {S : Finset Vertex} {a b i j : Vertex} {n q : ℕ}

def Selected (G : AdjTable) (S : Finset Vertex) : Prop :=
  ∀ x ∈ S, (hood G x).card = 4

theorem Selected.bound (s : Selected G S) : S.card ≤ fours G :=
  card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,s i hi⟩)

theorem Selected.extra (s : Selected G S) (h : b ∉ S) :
    S.card + isFour G b ≤ fours G := by
  by_cases four : (hood G b).card = 4
  · have t : Selected G (insert b S) :=
      fun x hx => (mem_insert.mp hx).elim (fun e => e.symm ▸ four) (s x)
    simpa only [card_insert_of_notMem h,isFour,if_pos four] using t.bound
  · simpa only [isFour,if_neg four,add_zero] using s.bound

theorem Selected.both (s : Selected G S) (ha : a ∉ S) (hb : b ∉ S) (ne : a ≠ b) :
    S.card + isFour G a + isFour G b ≤ fours G := by
  by_cases four : (hood G a).card = 4
  · have t : Selected G (insert a S) :=
      fun x hx => (mem_insert.mp hx).elim (fun e => e.symm ▸ four) (s x)
    simpa only [card_insert_of_notMem ha,isFour,if_pos four] using
      t.extra (b:=b) (by simp [hb,ne.symm])
  · simpa only [isFour,if_neg four,add_zero] using s.extra hb

def First (S : Finset Vertex) (n : ℕ) (a b : Vertex) :=
  a ∈ S ∧ (b ∈ S → a.val < b.val) ∧ (26 ≤ S.card+n → b ∈ S)

theorem Selected.first (s : Selected G S) (many : 25 ≤ S.card+n) (ne : a ≠ b)
    (markers : fours G+n ≤ 24 + isFour G a + isFour G b) :
    First S n a b ∨ First S n b a := by
  have e : a ∈ S ∨ b ∈ S := Classical.or_iff_not_imp_left.mpr fun ha =>
    Classical.byContradiction fun hb => by have := s.both ha hb ne;omega
  have x : 26 ≤ S.card+n → a ∈ S := fun hi =>
    Classical.byContradiction fun h => by
      have := s.extra h
      have t : isFour G b ≤ 1 := by unfold isFour;split <;> omega
      omega
  have y : 26 ≤ S.card+n → b ∈ S := fun hi =>
    Classical.byContradiction fun h => by
      have := s.extra h
      have t : isFour G a ≤ 1 := by unfold isFour;split <;> omega
      omega
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact (lt_or_gt_of_ne (show a.val ≠ b.val from fun e => ne (Fin.ext e))).elim
        (fun lt => .inl ⟨ha,fun _ => lt,y⟩) (fun lt => .inr ⟨hb,fun _ => lt,x⟩)
    · exact .inl ⟨ha,fun h => (hb h).elim,y⟩
  · exact .inr ⟨e.resolve_left ha,fun h => (ha h).elim,x⟩

def Covers (n q : ℕ) (children : Graph → Prop) :=
  Vacant q n ∧ 3 ≤ fours (edge q) ∧
    ∀ _pair : Paired (edge q), ∀ i j a b, edge q i j = true → Corners (edge q) i j a b →
      fours (edge q)+n ≤ 24 + isFour (edge q) a + isFour (edge q) b →
      Best (star (edge q) n i j) i (vertex n) →
      Budget (star (edge q) n i j) (n+1) →
      ∃ t, Same (star (edge q) n i j) (edge t) ∧ children t

def Sweep (n q : ℕ) (S : Finset Vertex) (children : Graph → Prop) :=
  Paired (edge q) → ∀ a b i j, First S n a b → edge q i j = true → Corners (edge q) i j a b →
    Best (star (edge q) n i j) i (vertex n) →
    Budget (star (edge q) n i j) (n+1) →
    ∃ t, Same (star (edge q) n i j) (edge t) ∧ children t

theorem Sweep.covers {children : Graph → Prop} (run : Sweep n q S children)
    (hn : n < 22) (free : Vacant q n) (s : Selected (edge q) S) (many : 25 ≤ S.card+n) :
    Covers n q children :=
  ⟨free,by have := s.bound;omega,fun pair i j a b e c m =>
    (s.first many c.1 m).elim
      (fun h => run pair a b i j h e c)
      (fun h => run pair b a i j h e ⟨c.1.symm,c.2.2.2.1,c.2.2.2.2,c.2.1,c.2.2.1⟩)⟩

theorem Covers.advance {children : Graph → Prop} (w : Covers n q children)
    {H : AdjTable} {u v a b : Vertex}
    (hn : n < 22) (c : Contractible H u v a b) (best : Best H u v)
    (rule : Pivot (fours (merge H u v)) n H u v)
    (pair : Paired (merge H u v))
    (same : Same (edge q) (merge H u v)) (cap : Budget H (n+1)) :
    ∃ g, Same (edge g) H ∧ children g :=
  let ⟨i,a,b,_,_,cut,bound,k,one,info⟩ := c.selected_single rule best hn same w.1 w.2.1
  have h : Paired (edge q) := by obtain ⟨p,e⟩ := same;exact pair.move e
  let ⟨j,e,ja,jb,eq⟩ := cut.asStar hn h one
  have properties : CountWitnesses (fours (edge q)) n H i (vertex n) (star (edge q) n i j) := eq ▸ info
  let ⟨iso,selected⟩ := properties.1
  let ⟨g,hg,ok⟩ := w.2.2 h i j a b e ⟨cut.2.2.1,cut.1,ja,cut.2.1,jb⟩ bound selected
    (cap.pull iso)
  ⟨g,transfer hg iso,ok⟩

end T22.Split.Stars
#print axioms T22.Split.Stars.Covers.advance
