import T22.FaceSigned

/-! Positive orientation is preserved by each accepted diagonal. -/
noncomputable section
open scoped RealInnerProductSpace Classical
open T22.Drawing T22.DrawingCounts Finset
namespace T22.FaceDraw
variable {Y : Config} {A T : Atlas} {i j k l m n : L}

def Direct (Y : Config) (A : Atlas) :=
  ∀ ⦃i j k⦄, A.Arc i j k → 0 < vol (Y i) (Y j) (Y k)

theorem initial_direct (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (reg : (s.contact d).atlas.Regular)
    (cov : Cover Y) (conn : ∀ i j, Reach Y i j) : Direct Y (s.contact d).atlas :=
  fun i j k a =>
    (reg.short i j a.edge).elim
      (fun ⟨c,t⟩ =>
        have h : 0 < vol (Y i) (Y j) (Y c) :=
          have ne := tri_vol ha g t.a.edge (back t.c.edge) t.b.edge
          ne.lt_or_gt.resolve_left fun e =>
            have real := s.orient_of_real (i := i) (j := c) (k := j)
              (by rw [vol_swap]; exact neg_pos.mpr e)
            have r := (s.contact d).tri (s.face_triangle d
              (back t.c.edge) (back t.b.edge) (back t.a.edge) real)
            t.a.not_rev reg r.b
        (t.a.next.symm.trans a.next) ▸ h)
      (fun ⟨c,_,t⟩ =>
        have h := (initial t reg).towards ha g nc s d t cov conn
        have eq : k = c := a.next.symm.trans t.a.next
        by rw [eq,vol_cycle]; exact h)

theorem direct_cut {x u y v : L} (sd : Direct Y A) (s : A.Cut x u y v) :
    Direct Y (A.split x u y v) :=
  fun i j k a =>
    if hn : Atlas.Side x u y v i j ∨ Atlas.Diagonal x y i j then
      have h₁ : 0 < vol (Y x) (Y u) (Y y) := sd s.old.a
      have h₂ : 0 < vol (Y y) (Y v) (Y x) := sd s.old.c
      have tr {i j k l : L} (e : (A.split x u y v).Arc i j k)
          (t : (A.split x u y v).Arc i j l) (h : 0 < vol (Y i) (Y j) (Y l)) :
          0 < vol (Y i) (Y j) (Y k) := (t.next.symm.trans e.next) ▸ h
      by
        rcases hn with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact tr a s.new.1.a h₁
        · exact tr a s.new.1.b (h₁.trans_eq (vol_cycle _ _ _))
        · exact tr a s.new.2.a h₂
        · exact tr a s.new.2.b (h₂.trans_eq (vol_cycle _ _ _))
        · exact tr a s.new.2.c (h₂.trans_eq (vol_cycle _ _ _).symm)
        · exact tr a s.new.1.c (h₁.trans_eq (vol_cycle _ _ _).symm)
    else
      have e := Or.resolve_right a.edge (fun e => hn (.inr e))
      sd ⟨e,(s.away e (fun h => hn (.inl h))).symm.trans a.next⟩

theorem direct_path {n : ℕ} (p : T.Reverse A n) (sd : Direct Y A) : Direct Y T := by
  induction p with
  | start => exact sd
  | erase c _ _ ih => exact ih (direct_cut sd c)

theorem common_in {a b u v : Label} (e : T.Sphere) (pure : T.Pure)
    (ab : T.edge a b) (au : T.edge a u) (av : T.edge a v)
    (bu : T.edge b u) (bv : T.edge b v) (uv : u ≠ v) : T.turn b a = u ∨ T.turn b a = v :=
  have sub : ({u,v} : Finset Label) ⊆ T.nbr a ∩ T.nbr b :=
    insert_subset (mem_inter.mpr ⟨Atlas.mem_nbr.mpr au,Atlas.mem_nbr.mpr bu⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨Atlas.mem_nbr.mpr av,Atlas.mem_nbr.mpr bv⟩))
  have eq := eq_of_subset_of_card_le sub ((Atlas.common_le e.toRegular ab).trans (by simp [uv]))
  have ⟨_,t⟩ := pure b a (e.rev ab)
  have hit : T.turn b a ∈ ({u,v} : Finset Label) :=
    by rw [eq,t.a.next]; exact mem_inter.mpr ⟨Atlas.mem_nbr.mpr t.b.edge,Atlas.mem_nbr.mpr (e.rev t.c.edge)⟩
  by simpa using hit

theorem no_four (e : T.Sphere) (pure : T.Pure)
    (ij : T.edge i j) (ik : T.edge i k) (il : T.edge i l)
    (jk : T.edge j k) (jl : T.edge j l) (kl : T.edge k l) : False :=
  have ht : ({j,k,l} : Finset Label).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  e.no_small i _ ht (by simp) (e.rev ij) fun x hx =>
    by
      simp only [mem_insert,mem_singleton] at hx ⊢
      rcases hx with rfl|rfl|rfl
      · exact Or.inr (common_in e pure ij ik il jk jl (e.ne kl))
      · exact (common_in e pure ik ij il (e.rev jk) kl (e.ne jl)).imp_right Or.inr
      · exact (common_in e pure il ij ik (e.rev jl) (e.rev kl) (e.ne jk)).imp_right Or.inl

end T22.FaceDraw
