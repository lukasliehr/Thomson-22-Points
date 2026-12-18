import T22.SplitOrbits

/-! A preferred split with a degree-four endpoint is the subdivision
of one edge followed by joining the new vertex to its two common
neighbors. No cyclic order is needed for this class of splits. -/
noncomputable section
namespace T22.Split.Layers
open Finset T22.Rank.Labels

def Paired (G : AdjTable) : Prop :=
  ∀ i j, G i j = true → (hood G i ∩ hood G j).card = 2

def rim (G : AdjTable) (i w j : Vertex) :=
  (j == i) || (j == w) || (G i j && G w j)

def star (G : AdjTable) (n : ℕ) (i w : Vertex) : AdjTable := fun a b =>
  if a.val == n then rim G i w b
  else if b.val == n then rim G i w a
  else G a b && !(((a == i) && (b == w)) || ((b == i) && (a == w)))

variable {G H : AdjTable} {n q : ℕ} {i u v w : Vertex} {C : Vertex → Bool} {c : Bool}

theorem Paired.move (h : Paired H) {p : Equiv.Perm Vertex}
    (e : ∀ a b, G a b = H (p a) (p b)) : Paired G :=
  fun i j ij =>
    Eq.trans (card_bij (t:=hood H (p i) ∩ hood H (p j)) (fun k _ => p k)
      (fun k hk => by simpa only [mem_inter,hood_mem,e] using hk)
      (fun _ _ _ _ f => p.injective f)
      (fun k hk => ⟨p.symm k,by simpa only [mem_inter,hood_mem,e,p.apply_symm_apply] using hk,
       p.apply_symm_apply _⟩)) (h _ _ ((e _ _).symm.trans ij))

theorem ActiveCut.unique (cut : ActiveCut (edge q) i u v C)
    (hn : n < 22)
    (one : (hood (detached (edge q) n i u v C c) (vertex n)).card = 4) :
    ∃ w, edge q i w = true ∧ w ≠ u ∧ w ≠ v ∧ C w = c ∧
      ∀ j, innerArc (edge q) i u v C c j = (j == w) := by
  obtain ⟨iu,iv,uv,_,_,t,f⟩ := cut
  obtain ⟨w,iw,wu,wv,wc⟩ : ∃ w, edge q i w = true ∧ w ≠ u ∧ w ≠ v ∧ C w = c :=
    by cases c <;> assumption
  have notSelf {j : Vertex} (h : edge q i j = true) : j ≠ i :=
    fun e => by rw [e] at h;simp [edge] at h
  have loop : edge q i i = false := by simp [edge]
  have fresh : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have e (j : Vertex) : j ∈ hood (detached (edge q) n i u v C c) (vertex n) ↔
      j=i ∨ j=u ∨ j=v ∨ innerArc (edge q) i u v C c j = true := by
    simp [hood_mem,detached,fresh,or_assoc]
  have hw : innerArc (edge q) i u v C c w = true :=
    by simp [innerArc,iw,wu,wv,wc]
  have ex : ({i,u,v,w} : Finset Vertex) =
      hood (detached (edge q) n i u v C c) (vertex n) := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,e,hw,or_true,true_or,true_and]
    · simp only [one]
      have ui := notSelf iu
      have vi := notSelf iv
      have wi := notSelf iw
      simp [ui.symm,vi.symm,wi.symm,wu.symm,wv.symm,uv]
  refine ⟨w,iw,wu,wv,wc,fun j => Bool.eq_iff_iff.mpr ?_⟩
  rw [beq_iff_eq]
  exact ⟨fun h =>
    have hj := (e j).mpr (.inr (.inr (.inr h)))
    by
      rw [← ex] at hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      all_goals first | rfl | simp [innerArc,loop] at h,
    fun r => r.symm ▸ hw⟩

theorem ActiveCut.asStar (cut : ActiveCut (edge q) i u v C)
    (hn : n < 22) (pair : Paired (edge q))
    (one : (hood (detached (edge q) n i u v C c) (vertex n)).card = 4) :
    ∃ w, edge q i w = true ∧
      edge q w u = true ∧ edge q w v = true ∧
      detached (edge q) n i u v C c = star (edge q) n i w := by
  obtain ⟨w,iw,wu,wv,wc,single⟩ := cut.unique hn one
  have corners : hood (edge q) i ∩ hood (edge q) w = {u,v} := by
    apply eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_inter,hood_mem] at hj
      simp only [mem_insert,mem_singleton]
      by_contra! bad
      have jc := (cut.2.2.2.2.1 j w hj.1 iw bad.1 bad.2 wu wv
        ((edge_sym q _ _).trans hj.2)).trans wc
      have arc : innerArc (edge q) i u v C c j = true :=
        by simp [innerArc,hj.1,bad.1,bad.2,jc]
      have jw : j = w := eq_of_beq ((single j).symm.trans arc)
      rw [jw] at hj
      simp [edge] at hj
    · simp [pair i w iw,cut.2.2.1]
  have adj (j : Vertex) : (edge q i j && edge q w j) = ((j == u) || (j == v)) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [mem_inter,hood_mem,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      mem_insert,mem_singleton] using
        (show j ∈ hood (edge q) i ∩ hood (edge q) w ↔ j ∈ ({u,v} : Finset Vertex) by rw [corners])
  have eq (j : Vertex) :
      ((j == i) || (j == u) || (j == v) || (j == w)) = rim (edge q) i w j := by
    rw [rim,adj]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true]
    tauto
  have wu' : edge q w u = true := hood_mem.mp (mem_inter.mp
    (show u ∈ hood (edge q) i ∩ hood (edge q) w from by rw [corners];simp)).2
  have wv' : edge q w v = true := hood_mem.mp (mem_inter.mp
    (show v ∈ hood (edge q) i ∩ hood (edge q) w from by rw [corners];simp)).2
  exact ⟨w,iw,wu',wv',funext fun a => funext fun b => by simp only [detached,star,single,eq]⟩

end T22.Split.Layers
#print axioms T22.Split.Layers.ActiveCut.asStar
