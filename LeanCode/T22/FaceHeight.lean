import T22.FaceCenter

noncomputable section
open scoped RealInnerProductSpace
namespace T22.Drawing.Center

variable {a b c e : V}

/-- Height supplied by cell covering whenever the circumcenter belongs
to the closed triangle. -/
def Inside (u : Center a b c) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = 1 →
    u.d • u.n = x • a + y • b + z • c → 0.817 < u.d

/-- A circumcenter on the perpendicular-bisector boundary belongs to the
closed segment, even if represented by another affine combination. -/
theorem midpoint (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (he : u.d^2 = p a b) : u.d • u.n = (1/2:ℝ) • a + (1/2:ℝ) • b + (0:ℝ) • c :=
  have eq : ⟪a+b,u.n⟫ = 2*u.d :=
    by rw [real_inner_comm,inner_add_right,u.ha,u.hb,two_mul]
  have hx : ‖(a+b)-(2*u.d) • u.n‖^2 = 0 :=
    have hm : ‖(2*u.d) • u.n‖^2 = (2*u.d)^2 := by
      rw [norm_smul,u.unit,Real.norm_eq_abs,mul_one,sq_abs]
    have h := norm_sub_sq_real (a+b) ((2*u.d) • u.n)
    have h₁ : ⟪a+b,(2*u.d) • u.n⟫ = (2*u.d)*(2*u.d) :=
      (real_inner_smul_right _ _ _).trans (congrArg ((2*u.d) * ·) eq)
    by linarith only [h,h₁,hm,norm_add_sq_real a b,congrArg (·^2) ha,congrArg (·^2) hb,show u.d^2 = (1+⟪a,b⟫)/2 from he]
  have hy : a+b = (2*u.d) • u.n := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  by rw [zero_smul,add_zero,← smul_add,hy,smul_smul,show (1/2:ℝ)*(2*u.d) = u.d by ring]

theorem height (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ab : ⟪a,b⟫ ≤ 0.795) (ac : ⟪a,c⟫ ≤ 0.795) (bc : ⟪b,c⟫ ≤ 0.795)
    (lac : 0.475 ≤ ⟪a,c⟫) (lbc : 0.475 ≤ ⟪b,c⟫)
    (last : u.z < 0 → 0.817 < u.d) (inside : u.Inside) : 0.817 < u.d :=
  if hx : u.x < 0 then u.rot.contact hb hc ha lbc
    ((real_inner_comm _ _).trans_le ab) ((real_inner_comm _ _).trans_le ac) hx
  else if hy : u.y < 0 then u.rot.rot.contact hc ha hb
    (lac.trans_eq (real_inner_comm _ _)) ((real_inner_comm _ _).trans_le bc) ab hy
  else if hz : u.z < 0 then last hz
  else inside _ _ _ (le_of_not_gt hx) (le_of_not_gt hy) (le_of_not_gt hz) u.total u.repr

theorem height_safe (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ab : ⟪a,b⟫ ≤ 0.795) (ac : ⟪a,c⟫ ≤ 0.795) (bc : ⟪b,c⟫ ≤ 0.795)
    (lac : 0.475 ≤ ⟪a,c⟫) (lbc : 0.475 ≤ ⟪b,c⟫)
    (h : t a b c ≤ 0) (inside : u.Inside) : 0.817 < u.d :=
  u.height ha hb hc ab ac bc lac lbc (fun hz =>
    have ht := le_antisymm h (u.across ha hb hc hz)
    have eq : u.d^2 = p a b := by rw [(u.relations ha hb hc).1,ht,mul_zero,add_zero]
    inside _ _ _ (by norm_num) (by norm_num) le_rfl (by norm_num) (u.midpoint ha hb eq)) inside

/-- Chords AB and CE project to crossing diagonals. AB is at least as far
out as CE along their common ray. -/
structure Outer (a b c e : V) where
  i : ℝ
  j : ℝ
  l : ℝ
  j0 : 0 < j
  j1 : j < 1
  scale : l ≤ 1
  eq : l • (i • a + (1-i) • b) = j • c + (1-j) • e

namespace Outer

theorem dot (o : Outer a b c e) (n : V) {d : ℝ} (ha : ⟪n,a⟫ = d) (hb : ⟪n,b⟫ = d) :
    o.l*d = o.j*⟪n,c⟫ + (1-o.j)*⟪n,e⟫ :=
  have h := congrArg (fun w => ⟪n,w⟫) o.eq
  by simpa only [inner_add_right,real_inner_smul_right,ha,hb,show o.i*d+(1-o.i)*d=d by ring] using h

theorem support (o : Outer a b c e) (u : Center a b c) : ⟪u.n,e⟫ ≤ u.d :=
  have h := o.dot u.n u.ha u.hb
  have h' := mul_le_mul_of_nonneg_right o.scale u.pos.le
  le_of_mul_le_mul_left
    (by linarith only [h,h',congrArg (o.j * ·) u.hc] :
      (1-o.j)*⟪u.n,e⟫ ≤ (1-o.j)*u.d) (sub_pos.mpr o.j1)

def swap (o : Outer a b c e) : Outer a b e c :=
  ⟨o.i,1-o.j,o.l,sub_pos.mpr o.j1,sub_lt_self _ o.j0,o.scale,
    o.eq.trans (by rw [sub_sub_cancel,add_comm])⟩

theorem either_side (o : Outer a b c e) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hp : 0 ≤ 1+⟪a,b⟫) : t a b c ≤ 0 ∨ t a b e ≤ 0 :=
  have h₁ : ⟪a+b,a⟫ = 1+⟪a,b⟫ :=
    by rw [inner_add_left,real_inner_self_eq_norm_sq,ha,one_pow,real_inner_comm a b]
  have h₂ : ⟪a+b,b⟫ = 1+⟪a,b⟫ :=
    by rw [inner_add_left,real_inner_self_eq_norm_sq,hb,one_pow,add_comm]
  have h := o.dot (a+b) h₁ h₂
  have hc : ⟪a+b,c⟫ = 2*t a b c + (1+⟪a,b⟫) := by simp only [inner_add_left,t,p]; ring
  have he : ⟪a+b,e⟫ = 2*t a b e + (1+⟪a,b⟫) := by simp only [inner_add_left,t,p]; ring
  or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun ht =>
    by linarith only [h,mul_le_mul_of_nonneg_right o.scale hp,congrArg (o.j * ·) hc,congrArg ((1-o.j) * ·) he,mul_pos o.j0 (lt_of_not_ge hn),mul_pos (sub_pos.mpr o.j1) ht]

theorem heights (o : Outer a b c e) (u : Center a b c) (v : Center a b e)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (he : ‖e‖ = 1)
    (ab : ⟪a,b⟫ ≤ 0.795) (ac : ⟪a,c⟫ ≤ 0.795) (bc : ⟪b,c⟫ ≤ 0.795)
    (ae : ⟪a,e⟫ ≤ 0.795) (be : ⟪b,e⟫ ≤ 0.795)
    (lac : 0.475 ≤ ⟪a,c⟫) (lbc : 0.475 ≤ ⟪b,c⟫)
    (lae : 0.475 ≤ ⟪a,e⟫) (lbe : 0.475 ≤ ⟪b,e⟫)
    (ui : u.Inside) (vi : v.Inside) : 0.817 < u.d ∧ 0.817 < v.d :=
  have hp : 0 ≤ 1 + ⟪a,b⟫ := by linarith only [norm_add_sq_real a b,sq_nonneg ‖a+b‖,congrArg (·^2) ha,congrArg (·^2) hb]
  (o.either_side ha hb hp).elim
    (fun h =>
      have h₁ := u.height_safe ha hb hc ab ac bc lac lbc h ui
      ⟨h₁,v.height ha hb he ab ae be lae lbe
        (fun hz => h₁.trans_le (v.compare u hz (o.support u))) vi⟩)
    (fun h =>
      have h₂ := v.height_safe ha hb he ab ae be lae lbe h vi
      ⟨u.height ha hb hc ab ac bc lac lbc
        (fun hz => h₂.trans_le (u.compare v hz (o.swap.support v))) ui,h₂⟩)

end Outer

end T22.Drawing.Center
