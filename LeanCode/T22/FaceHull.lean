import T22.FaceQuadrilateral

/-! The small region is the positive hull of the four corners. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V} {Y : Config} {i j k l : L}

def Hull (a b c d x : V) : Prop :=
  ∃ p q r s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ x = p • a + q • b + r • c + s • d

theorem Hull.rot (h : Hull a b c d x) : Hull c d b a x :=
  have ⟨p,q,r,s,hp,hq,hr,hs,e⟩ := h
  ⟨r,s,q,p,hr,hs,hq,hp,by rw [e]; abel⟩

theorem Hull.swap (h : Hull a b c d x) : Hull a b d c x :=
  have ⟨p,q,r,s,hp,hq,hr,hs,e⟩ := h
  ⟨p,q,s,r,hp,hq,hs,hr,by rw [e]; abel⟩

theorem Cone.hull (h : Cone a b c x) : Hull a b c d x :=
  have ⟨p,q,r,hp,hq,hr,e⟩ := h
  ⟨p,q,r,0,hp,hq,hr,le_rfl,by rw [zero_smul,add_zero,e]⟩

theorem Hull.corner (a b c d : V) : Hull a b c d a :=
  ⟨1,0,0,0,zero_le_one,le_rfl,le_rfl,le_rfl,by simp⟩

theorem Hull.triangles (h : Hull a b c d x) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (he : u • a + v • b = w • c + d) :
    Cone a b c x ∨ Cone a b d x :=
  have ⟨p,q,r,s,hp,hq,hr,hs,e⟩ := h
  if t : s*w ≤ r then
    Or.inl ⟨p+s*u,q+s*v,r-s*w,add_nonneg hp (mul_nonneg hs hu.le),
      add_nonneg hq (mul_nonneg hs hv.le), sub_nonneg.mpr t,
      by rw [e]; linear_combination (norm := module) -s • he⟩
  else
    have h₁ := div_nonneg hr hw.le
    have h₂ : s-(r/w) ≥ 0 := sub_nonneg.mpr ((div_le_iff₀ hw).mpr (le_of_not_ge t))
    Or.inr ⟨p+(r/w)*u,q+(r/w)*v,s-r/w,add_nonneg hp (mul_nonneg h₁ hu.le),
      add_nonneg hq (mul_nonneg h₁ hv.le),h₂,
      by
        have eq := congrArg (fun z => (r/w) • z) he
        simp only [smul_add,smul_smul,div_mul_cancel₀ _ hw.ne'] at eq
        linear_combination (norm := module) e - eq⟩

theorem Hull.nonneg (h : Hull a b c d x) (ha : 0 ≤ ⟪z,a⟫) (hb : 0 ≤ ⟪z,b⟫)
    (hc : 0 ≤ ⟪z,c⟫) (hd : 0 ≤ ⟪z,d⟫) : 0 ≤ ⟪z,x⟫ :=
  have ⟨p,q,r,s,hp,hq,hr,hs,e⟩ := h
  by
    rw [e]
    simp only [inner_add_right,real_inner_smul_right]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hp ha) (mul_nonneg hq hb))
      (mul_nonneg hr hc)) (mul_nonneg hs hd)

namespace Ring4

variable (q : Ring4 Y i j k l)
include q

theorem exterior (ha : admissible Y) (cov : Cover Y) :
    ∃ m, ¬Hull (Y i) (Y j) (Y k) (Y l) (Y m) :=
  let z := Y i + Y j
  have ha₁ : 0 < ⟪z,Y i⟫ :=
    by rw [show z = Y i + Y j from rfl,inner_add_left,real_inner_self_eq_norm_sq,ha.2,one_pow,real_inner_comm (Y i) (Y j)]; exact q.hemisphere ha
  have ha₂ : 0 < ⟪z,Y j⟫ :=
    by rw [show z = Y i + Y j from rfl,inner_add_left,real_inner_self_eq_norm_sq,ha.2,one_pow,add_comm]; exact q.hemisphere ha
  have ha₃ : 0 < ⟪z,Y k⟫ :=
    by rw [show z = Y i + Y j from rfl,inner_add_left]; linarith only [adj_bound q.ik,adj_bound q.jk]
  have ha₄ : 0 < ⟪z,Y l⟫ :=
    by rw [show z = Y i + Y j from rfl,inner_add_left]; linarith only [adj_bound q.il,adj_bound q.jl]
  have hn : z ≠ 0 := fun e => by simp [e] at ha₁
  have hv : ‖-(‖z‖⁻¹) • z‖ = 1 :=
    by rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have ⟨m,hm⟩ := cov _ hv
  ⟨m,fun h =>
    have hz := h.nonneg ha₁.le ha₂.le ha₃.le ha₄.le
    have hp := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (norm_nonneg z))) hz
    by rw [real_inner_smul_left] at hm; linarith only [hp,hm]⟩

def border (a b c d z : V) := Side a c z ∨ Side a d z ∨ Side b c z ∨ Side b d z

theorem leave (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (hx : Hull (Y i) (Y j) (Y k) (Y l) x)
    (hy : ¬Hull (Y i) (Y j) (Y k) (Y l) y) (hxx : 0 < ⟪x,x⟫) (hxy : 0 < ⟪x,y⟫) :
    ∃ z, Side x y z ∧ z ≠ 0 ∧ border (Y i) (Y j) (Y k) (Y l) z :=
  have ⟨_,_,_,a,b,c,e⟩ := q.cross ha g nc
  have o₁ : ¬Cone (Y i) (Y j) (Y k) y := fun h => hy h.hull
  have o₂ : ¬Cone (Y i) (Y j) (Y l) y := fun h => hy h.hull.swap
  (hx.triangles a b c e).elim
    (fun h =>
      have ⟨z,hz,he,u⟩ := pair_exit h o₁ o₂ (q.opposite ha g nc) hxx hxy
      ⟨z,hz,pos_path he,u.elim (fun h => .inr (.inr (.inl h)))
        fun h => h.elim (fun h => .inl h.swap) fun h =>
          h.elim (fun h => .inr (.inr (.inr h))) fun h => .inr (.inl h.swap)⟩)
    (fun h =>
      have ⟨z,hz,he,u⟩ := pair_exit h o₂ o₁ (q.right.opposite ha g nc) hxx hxy
      ⟨z,hz,pos_path he,u.elim (fun h => .inr (.inr (.inr h)))
        fun h => h.elim (fun h => .inr (.inl h.swap)) fun h =>
          h.elim (fun h => .inr (.inr (.inl h))) fun h => .inl h.swap⟩)

theorem boundary (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (empty : ∀ m ∉ ({i,j,k,l} : Finset Label), ¬Hull (Y i) (Y j) (Y k) (Y l) (Y m))
    (hx : Hull (Y i) (Y j) (Y k) (Y l) x) (hxx : ‖x‖ = 1) :
    Boundary Y {i,j,k,l} x :=
  fun m hm he =>
    have ⟨_,hz,ne,u⟩ := q.leave ha g nc hx (empty m hm) (unit_pos hxx) (lt_trans (by norm_num) he)
    u.elim
      (fun e => boundary_of_side (by simp) (by simp) q.ik e hz ne)
      (fun h => h.elim
        (fun e => boundary_of_side (by simp) (by simp) q.il e hz ne)
        (fun h => h.elim
          (fun e => boundary_of_side (by simp) (by simp) q.jk e hz ne)
          (fun e => boundary_of_side (by simp) (by simp) q.jl e hz ne)))

end Ring4
end T22.FaceDraw
