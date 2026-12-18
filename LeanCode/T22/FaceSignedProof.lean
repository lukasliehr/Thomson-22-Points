import T22.FaceUncross

/-! Every oriented sector is empty in the completed mesh. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {Y : Config} {i j k l m n : L}
    {T : Atlas} {d : Degrees Y} {s : Seed Y} {p : ℕ}

theorem vol_ne (h : 0 < vol (Y i) (Y j) (Y k)) : j ≠ k :=
  fun e => by rw [e] at h; linarith only [h,vol_swap (Y i) (Y k) (Y k)]

theorem signed (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (reg : (s.contact d).atlas.Regular) (cov : Cover Y) (conn : ∀ a b, Reach Y a b)
    (path : T.Reverse (s.contact d).atlas p) (ts : T.Sphere) (pure : T.Pure)
    (st : Supported Y T) : Signed Y T :=
  have direct := direct_path path (initial_direct ha g nc s d reg cov conn)
  have clean := fun {i j} (e : T.edge i j) => avoid_contact ha g nc s d reg cov conn path e
  ⟨fun tri => direct tri.a,
   fun {i j k m} tri im h₁ h₂ =>
    have hp := direct tri.a
    have ⟨r,t,u,he⟩ := span hp.ne' (Y m)
    have h₃ : 0 < vol (Y i) (Y j) (Y m) := h₁
    have h₄ : 0 < vol (Y i) (Y m) (Y k) := h₂
    have hm := ts.ne im
    have jm := vol_ne h₃
    have km := (vol_ne h₄).symm
    have ik := ts.rev tri.c.edge
    have hu : 0 < u :=
      have e : vol (Y i) (Y j) (Y m) = u * vol (Y i) (Y j) (Y k) := by rw [he];simp [vol];ring
      pos_of_mul_pos_left (h₁.trans_eq e) hp.le
    have ht : 0 < t :=
      have e : vol (Y i) (Y m) (Y k) = t * vol (Y i) (Y j) (Y k) := by rw [he];simp [vol];ring
      pos_of_mul_pos_left (h₂.trans_eq e) hp.le
    if hr : 0 ≤ r then
      empty_cycle ha g d (st.floor ha _ _ tri.a.edge) (st.floor ha _ _ ik)
        (st.floor ha _ _ tri.b.edge) (clean tri.a.edge) (clean ik) (clean tri.b.edge)
        hp.ne' (by grind) ⟨r,t,u,hr,ht.le,hu.le,he⟩
    else
      let z := -r • Y i + Y m
      have nz : 0 < ⟪Y i,z⟫ :=
        by
          rw [show z = -r • Y i + Y m from rfl,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha.2]
          linarith only [lt_of_not_ge hr,st.floor ha _ _ im]
      uncross ha g nc reg cov conn path ts pure st
        (ts.ne tri.a.edge) (ts.ne ik) jm.symm km.symm im tri.b.edge (pos_path nz)
        ⟨-r,1,neg_nonneg.mpr (le_of_not_ge hr),zero_le_one,by rw [one_smul]⟩
        ⟨t,u,ht.le,hu.le,by rw [show z = -r • Y i + Y m from rfl,he];module⟩⟩

end T22.FaceDraw
