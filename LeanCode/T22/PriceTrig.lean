import T22.PriceAngles
import Mathlib.Tactic.LinearCombination

/-! For a face, write ξ for the sum of its endpoint angles minus its
opposite angle. Direct addition identities give tan(ξ/2) without an
area formula or choices of a branch for a complex logarithm. -/
noncomputable section
namespace T22.Price.Chart
open Real Drawing.Angle Strong

def delta (t u v : ℝ) := 1+2*t*u*v-t^2-u^2-v^2

def turn (t u v : ℝ) := angle v t u + angle u t v - angle t u v

structure Trig (θ a b d : ℝ) : Prop where
  cosEq : cos θ * d = a
  sinEq : sin θ * d = b
  lt : θ < π

variable {t u v h : ℝ}

theorem radSq (hu : Fan.Clip u) : rad u ^ 2 = 1-u^2 :=
  Real.sq_sqrt (by nlinarith only [hu.1,hu.2])

theorem trig (hu : Fan.Clip u) (hv : Fan.Clip v) (hh : 0 < h) (he : h^2 = delta t u v) :
    Trig (angle t u v) (t-u*v) h (rad u*rad v) :=
  have hp := mul_pos (Fan.positive hu) (Fan.positive hv)
  have h₁ : (rad u*rad v)^2 = (t-u*v)^2 + h^2 :=
    by rw [mul_pow,radSq hu,radSq hv,he,delta]; ring
  have h₂ := (sq_lt_sq₀ (abs_nonneg (t-u*v)) hp.le).mp
    (by linarith only [h₁, sq_abs (t-u*v), sq_pos_of_pos hh])
  have hm : -1 < (t-u*v)/(rad u*rad v) := (lt_div_iff₀ hp).mpr
    (by simpa only [neg_one_mul] using (abs_lt.mp h₂).1)
  have ht : (t-u*v)/(rad u*rad v) ≤ 1 :=
    (div_le_iff₀ hp).mpr (by simpa only [one_mul] using (abs_lt.mp h₂).2.le)
  have hc : cos (angle t u v)*(rad u*rad v) = t-u*v :=
    (congrArg (· * (rad u*rad v)) (cos_arccos hm.le ht)).trans (div_mul_cancel₀ _ hp.ne')
  have hs : 0 ≤ sin (angle t u v) :=
    sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have e : (sin (angle t u v)*(rad u*rad v))^2 = h^2 :=
    by
      rw [mul_pow,Real.sin_sq]
      linear_combination h₁ - congrArg (·^2) hc
  ⟨hc,(sq_eq_sq₀ (mul_nonneg hs hp.le) hh.le).mp e,arccos_lt_pi.mpr hm⟩


theorem expand {α β γ a b c x y z : ℝ} (h₁ : Trig α a h x) (h₂ : Trig β b h y)
    (h₃ : Trig γ c h z) :
    sin (α+β-γ)*(x*y*z) = h*((a+b)*c-a*b+h^2) ∧
    cos (α+β-γ)*(x*y*z) = (a*b-h^2)*c+h^2*(a+b) :=
  ⟨calc
    _ = (sin α*x*(cos β*y) + cos α*x*(sin β*y))*(cos γ*z) -
        (cos α*x*(cos β*y) - sin α*x*(sin β*y))*(sin γ*z) := by
      rw [sin_sub,sin_add,cos_add]
      ring
    _ = _ := by rw [h₁.sinEq,h₁.cosEq,h₂.sinEq,h₂.cosEq,h₃.sinEq,h₃.cosEq]; ring,
   calc
    _ = (cos α*x*(cos β*y) - sin α*x*(sin β*y))*(cos γ*z) +
        (sin α*x*(cos β*y) + cos α*x*(sin β*y))*(sin γ*z) := by
      rw [cos_sub,sin_add,cos_add]
      ring
    _ = _ := by rw [h₁.sinEq,h₁.cosEq,h₂.sinEq,h₂.cosEq,h₃.sinEq,h₃.cosEq]; ring⟩


theorem half_ratio {θ D R K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (hs : sin θ * D = h*R*K) (hc : (1+cos θ)*D = h^2*K) :
    tan (θ/2) = R/h :=
  have e : 2*(θ/2) = θ := by ring
  have h₁ : 2*sin (θ/2)*cos (θ/2)*D = h*R*K :=
    (congrArg (· * D) ((sin_two_mul _).symm.trans (congrArg sin e))).trans hs
  have h₂ : 2*cos (θ/2)^2*D = h^2*K := by
    rw [← hc,← e,cos_two_mul]
    ring_nf
  have hb : 0 < 2*cos (θ/2)^2*D := (mul_pos (sq_pos_of_pos hh) hK).trans_eq h₂.symm
  have ht : cos (θ/2) ≠ 0 := fun h0 => hb.ne' (by rw [h0]; ring)
  mul_right_cancel₀ hb.ne' <| calc
    _ = 2*sin (θ/2)*cos (θ/2)*D := by rw [tan_eq_sin_div_cos]; field_simp
    _ = _ := by rw [h₁,h₂]; field_simp


theorem tangent (ht : Fan.Clip t) (hu : Fan.Clip u) (hv : Fan.Clip v)
    (hh : 0 < h) (he : h^2 = delta t u v) :
    -(π/2) < turn t u v / 2 ∧ tan (turn t u v / 2) = (1+t-u-v)/h :=
  have ha := trig ht hu hh (show h^2 = delta v t u from he.trans (by unfold delta; ring))
  have hb := trig ht hv hh (show h^2 = delta u t v from he.trans (by unfold delta; ring))
  have hc := trig hu hv hh he
  have pair := expand ha hb hc
  let K := (1-t)*(u+1)*(v+1)
  let D := (rad t*rad u)*(rad t*rad v)*(rad u*rad v)
  have hp : 0 < K := mul_pos (mul_pos (by linarith only [ht.2]) (by linarith only [hu.1]))
    (by linarith only [hv.1])
  have e : D = (1-t^2)*(1-u^2)*(1-v^2) :=
    calc
      _ = (rad t)^2*(rad u)^2*(rad v)^2 := by unfold D; ring
      _ = _ := by rw [radSq ht,radSq hu,radSq hv]
  have hs : sin (turn t u v) * D = h * (1+t-u-v) * K :=
    pair.1.trans (by rw [he]; unfold delta K; ring)
  have hz : (1+cos (turn t u v))*D = h^2*K := by
    rw [add_mul,one_mul,show cos (turn t u v)*D = _ from pair.2,e,he]
    unfold delta K
    ring
  have hg := hc.lt
  have h0 : 0 ≤ angle v t u := arccos_nonneg _
  have h1 : 0 ≤ angle u t v := arccos_nonneg _
  ⟨by unfold turn; linarith only [hg,h0,h1],half_ratio hh hp hs hz⟩

theorem combine {a b : ℝ} (ha : -(π/2) < a/2) (hb : -(π/2) < b/2)
    (h : 0 ≤ tan (a/2) + tan (b/2)) : 0 ≤ a+b :=
  le_of_not_gt fun h' =>
    have hh := tan_lt_tan_of_lt_of_lt_pi_div_two (y := -(b/2)) ha
      (by linarith only [hb]) (by linarith only [h'])
    by rw [tan_neg] at hh; linarith only [hh,h]

end T22.Price.Chart
