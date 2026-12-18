import T22.PriceDelaunay

/-! The two opposite vertices share the same orthonormal coordinates.
The agreement of the Gram matrices follows by polarizing the squared
determinant identity. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open scoped RealInnerProductSpace

def plus (t : ℝ) := √(2+2*t)
def minus (t : ℝ) := √(2-2*t)
def scale (t : ℝ) := √(1-t^2)

def point (t u v h : ℝ) : V :=
  !₂[(u+v)/plus t,(u-v)/minus t,h/scale t]

def shape (t u v sign : ℝ) : V :=
  point t u v (sign * √(delta t u v))

theorem polar {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    vol a b c * vol a b d =
      (1-⟪a,b⟫^2)*⟪c,d⟫ - ⟪a,c⟫*⟪a,d⟫ - ⟪b,c⟫*⟪b,d⟫ +
        ⟪a,b⟫ * (⟪a,c⟫*⟪b,d⟫ + ⟪b,c⟫*⟪a,d⟫) :=
  have h₁ := detGram a b (c+d)
  have h₂ := detGram a b c
  have h₃ := detGram a b d
  have hv : vol a b (c+d) = vol a b c + vol a b d := by simp [vol]; ring
  by
    simp only [hv,inner_add_left,inner_add_right,real_inner_self_eq_norm_sq,ha,hb,
      real_inner_comm c d] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]


theorem chart_dot {t u v x y h k z : ℝ} (ht : Fan.Clip t)
    (he : h*k = (1-t^2)*z - u*x - v*y + t*(u*y+v*x)) :
    ⟪point t u v h, point t x y k⟫ = z :=
  have hp : 0 < 2+2*t := by linarith only [ht.1]
  have hm : 0 < 2-2*t := by linarith only [ht.2]
  have hs : 0 < 1-t^2 := by nlinarith only [ht.1,ht.2]
  by
    rw [Rank.inner_xyz]
    simp only [point,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,show ∀ a b c : ℝ, (![a,b,c] : Fin 3 → ℝ) 2 = c from fun _ _ _ => rfl,
      div_mul_div_comm,← sq,plus,minus,scale, Real.sq_sqrt hp.le,Real.sq_sqrt hm.le,
      Real.sq_sqrt hs.le,he]
    rw [div_add_div _ _ hp.ne' hm.ne',div_add_div _ _ (mul_pos hp hm).ne' hs.ne',div_eq_iff (mul_pos (mul_pos hp hm) hs).ne']
    ring


variable {a b c d : V}

def body (a b c : V) (s : ℝ) := shape ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ s

theorem body_eq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (s : ℝ) :
    body a b c s = point ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ (s * |vol a b c|) :=
  by rw [body,shape,← delta_pos ha hb hc,sqrt_sq (abs_nonneg _)]

theorem ordinary (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ht : Fan.Clip ⟪a,b⟫) {s : ℝ} (hs : s^2=1) :
    ‖body a b c s‖ = 1 :=
  have h : ⟪body a b c s, body a b c s⟫ = ⟪c,c⟫ :=
    by
      rw [body_eq ha hb hc]
      exact chart_dot ht ((show s * |vol a b c| * (s * |vol a b c|) = vol a b c * vol a b c from
        by rw [← sq,mul_pow,hs,one_mul,sq_abs,sq]).trans (polar ha hb))
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by simpa only [real_inner_self_eq_norm_sq,hc] using h)

theorem opposite_abs {x y : ℝ} (h : x*y<0) : 1 * |x| * (-1 * |y|) = x*y :=
  by rw [one_mul,neg_one_mul,mul_neg,← abs_mul,abs_of_neg h,neg_neg]


def toll (u v : V) (t : ℝ) := ‖u‖ * plus t + ‖v‖ * minus t

theorem coupling (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (ht : Fan.Clip ⟪a,b⟫) (hs : vol a b c * vol a b d < 0) (u v : V) :
    ⟪u+v,body a b c 1⟫ + ⟪u-v,body a b d (-1)⟫ ≤ toll u v ⟪c,d⟫ :=
  let x := body a b c 1
  let y := body a b d (-1)
  have hx : ‖x‖ = 1 := ordinary ha hb hc ht (by norm_num)
  have hy : ‖y‖ = 1 := ordinary ha hb hd ht (by norm_num)
  have he : ⟪x,y⟫ = ⟪c,d⟫ := by
    rw [show x = _ from body_eq ha hb hc 1, show y = _ from body_eq ha hb hd (-1)]
    exact chart_dot ht ((opposite_abs hs).trans (polar ha hb))
  have hp : ‖x+y‖ = plus ⟪c,d⟫ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans
      (congrArg Real.sqrt (by rw [norm_add_sq_real,hx,hy,he]; ring))
  have hm : ‖x-y‖ = minus ⟪c,d⟫ :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans
      (congrArg Real.sqrt (by rw [norm_sub_sq_real,hx,hy,he]; ring))
  calc
    _ = ⟪u,x+y⟫ + ⟪v,x-y⟫ :=
      by simp only [x,y,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]; ring
    _ ≤ _ := (add_le_add (real_inner_le_norm u _) (real_inner_le_norm v _)).trans_eq
      (by rw [hp,hm]; rfl)

end T22.Price.Chart
