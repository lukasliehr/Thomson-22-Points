import T22.FaceTransfer

/-!
# Heights in a cell
The coordinates of the circumcenter relative to the corners determine
which side it lies beyond. In the contact-side case the two scalar
equations below replace the explicit square roots and slope divisions.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Drawing

structure Center (a b c : V) where
  n : V
  d : ℝ
  unit : ‖n‖ = 1
  pos : 0 < d
  ha : ⟪n,a⟫ = d
  hb : ⟪n,b⟫ = d
  hc : ⟪n,c⟫ = d
  x : ℝ
  y : ℝ
  z : ℝ
  total : x+y+z = 1
  repr : d • n = x • a + y • b + z • c

namespace Center
variable {a b c e : V}

def rot (u : Center a b c) : Center b c a :=
  ⟨u.n,u.d,u.unit,u.pos,u.hb,u.hc,u.ha,u.y,u.z,u.x,
   by linarith only [u.total], u.repr.trans (by abel)⟩

def p (a b : V) := (1+⟪a,b⟫)/2
def t (a b c : V) := (⟪a,c⟫ + ⟪b,c⟫)/2 - p a b
def s (a b c : V) := (⟪a,c⟫ - ⟪b,c⟫)/2

theorem upper (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    u.d^2 ≤ p a b :=
  have h : 2*u.d ≤ ‖a+b‖ :=
    calc
      _ = ⟪u.n,a+b⟫ := by rw [inner_add_right,u.ha,u.hb,two_mul]
      _ ≤ _ := (real_inner_le_norm _ _).trans_eq (by rw [u.unit,one_mul])
  show u.d^2 ≤ (1+⟪a,b⟫)/2 from by linarith only [norm_add_sq_real a b, congrArg (·^2) ha,congrArg (·^2) hb,pow_le_pow_left₀ (mul_pos (by norm_num) u.pos).le h 2]

theorem dot_eq (u : Center a b c) (v : V) (hv : ⟪u.n,v⟫ = u.d) :
    u.d^2 = u.x*⟪a,v⟫ + u.y*⟪b,v⟫ + u.z*⟪c,v⟫ :=
  calc
    _ = ⟪u.d • u.n,v⟫ := by rw [real_inner_smul_left,hv,sq]
    _ = _ := by rw [u.repr,inner_add_left,inner_add_left,real_inner_smul_left,
                      real_inner_smul_left,real_inner_smul_left]

theorem relations (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    u.d^2 = p a b + u.z * t a b c ∧
    (u.x-u.y)*(1-p a b) + u.z*s a b c = 0 ∧
    (u.x-u.y)*s a b c + t a b c + u.z*(1-p a b-2*t a b c) = 0 :=
  have h₁ := u.dot_eq a u.ha
  have h₂ := u.dot_eq b u.hb
  have h₃ := u.dot_eq c u.hc
  by
    simp only [real_inner_self_eq_norm_sq,ha,hb,hc,real_inner_comm a b,real_inner_comm a c,
      real_inner_comm b c,one_pow] at h₁ h₂ h₃
    simp only [t,p,s]
    exact ⟨by linarith only [h₁,h₂,u.total,congrArg (· * ⟪a,b⟫) u.total],
      by linarith only [h₁,h₂],
      by linarith only [h₁,h₂,h₃,u.total,congrArg (· * ⟪a,b⟫) u.total,congrArg (· * ⟪a,c⟫) u.total,congrArg (· * ⟪b,c⟫) u.total]⟩


theorem across (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hz : u.z < 0) : 0 ≤ t a b c :=
  have he := (u.relations ha hb hc).1
  le_of_not_gt fun lt => by linarith only [he,u.upper ha hb,mul_pos_of_neg_of_neg hz lt]

/- A circumcenter across a contact side has height above the threshold.
The full-precision estimate only needs a coarse lower bound on its third
barycentric coordinate. -/
set_option maxHeartbeats 1000000 in
theorem contact (u : Center a b c) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ab : 0.475 ≤ ⟪a,b⟫) (ac : ⟪a,c⟫ ≤ 0.795) (bc : ⟪b,c⟫ ≤ 0.795)
    (hz : u.z < 0) : 0.817 < u.d :=
  let q := 1-p a b
  let r := t a b c
  let w := s a b c
  have ⟨h₁,h₂,h₃⟩ := u.relations ha hb hc
  have ht : 0 ≤ r := u.across ha hb hc hz
  have hq : q = 1-p a b := rfl
  have hw : w = (⟪a,c⟫ - ⟪b,c⟫)/2 := rfl
  have hr : r = (⟪a,c⟫ + ⟪b,c⟫)/2 - p a b := rfl
  have hp : 0.7375 ≤ p a b := by linarith only [ab,show p a b = (1+⟪a,b⟫)/2 from rfl]
  have hm : 0.205 ≤ q := by linarith only [ht,hq,hr,ac,bc]
  have hn : q ≤ 0.2625 := by linarith only [hp,hq]
  have hu : r ≤ 0.0575 := by linarith only [hp,hr,ac,bc]
  have hv : 0.1475 ≤ q-2*r := by linarith only [hq,hp,hr,ac,bc]
  have hs : w^2 ≤ 0.0575^2 :=
    sq_le_sq' (by linarith only [hw,ac,bc,hp,ht,hr]) (by linarith only [hw,ac,bc,hp,ht,hr])
  have hD : 0.026 ≤ q*(q-2*r)-w^2 :=
    by linarith only [hs,mul_le_mul hm hv (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.205).trans hm)]
  have eq : u.z * (q*(q-2*r)-w^2) = -q*r :=
    have h2 : (u.x-u.y)*q+u.z*w = 0 := h₂
    have h3 : (u.x-u.y)*w+r+u.z*(q-2*r) = 0 := h₃
    by linarith only [congrArg (q * ·) h3,congrArg (w * ·) h2]
  have zlo : -0.6 ≤ u.z :=
    le_of_not_gt fun zl => by linarith only [eq,mul_le_mul hn hu ht (by norm_num),mul_lt_mul_of_pos_right zl ((by norm_num : (0:ℝ) < 0.026).trans_le hD),hD]
  have ge : u.d^2 = p a b+u.z*r := h₁
  lt_of_not_ge fun d => by linarith only [ge,hp,mul_le_mul_of_nonneg_right zlo ht,hu,pow_le_pow_left₀ u.pos.le d 2]

/-- At a supported inserted side the opposite plane has no larger height.
This uses the sign of the third coordinate directly. -/
theorem compare (u : Center a b c) (v : Center a b e) (hz : u.z < 0)
    (support : ⟪v.n,c⟫ ≤ v.d) : v.d ≤ u.d :=
  have ht : ⟪v.n,u.d • u.n⟫ ≤ u.d := (real_inner_le_norm _ _).trans_eq
    (by rw [v.unit,norm_smul,u.unit,Real.norm_eq_abs,abs_of_pos u.pos,one_mul,mul_one])
  have he : ⟪v.n,u.d • u.n⟫ = u.x*v.d + u.y*v.d + u.z*⟪v.n,c⟫ :=
    by rw [u.repr,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,v.ha,v.hb]
  by linarith only [he,ht,congrArg (· * v.d) u.total,mul_le_mul_of_nonpos_left support hz.le]

end Center
end T22.Drawing
