import T22.ChartHeightValue

noncomputable section
namespace T22.Price.Chart.Fit.Height
open Real

theorem bracket {D k P a b e t : ℝ} (ha : 0 < a) (hk : a ≤ k)
    (he : 0 < e) (hb : e ≤ b) (hp : b ≤ P)
    (hl : t ≤ a * (e * (2*b-e))) (hm : |k * P^2 - D| ≤ t) :
    |√D / √k - P| ≤ e :=
  have hk' := ha.trans_le hk
  have ht : t ≤ k * (P^2 - (P-e)^2) :=
    hl.trans <| mul_le_mul hk (by nlinarith only [mul_le_mul_of_nonneg_left hp he.le])
      (by nlinarith only [he, hb, mul_le_mul_of_nonneg_left hb he.le]) hk'.le
  have hlow : k * (P-e)^2 ≤ D := by linarith only [ht,(abs_le.mp hm).2]
  have hD := (mul_nonneg hk'.le (sq_nonneg (P-e))).trans hlow
  have hhigh : D ≤ k * (P+e)^2 := by
    linarith only [ht,(abs_le.mp hm).1,mul_nonneg hk'.le (sq_nonneg e)]
  have hz := sqrt_pos.mpr hk'
  have hs : k * (√D / √k)^2 = D :=
    by rw [div_pow,sq_sqrt hD,sq_sqrt hk'.le,mul_div_cancel₀ _ hk'.ne']
  have hn : 0 ≤ P-e := sub_nonneg.mpr (hb.trans hp)
  have hn' : 0 ≤ √D / √k := div_nonneg (sqrt_nonneg _) hz.le
  have lo := (sq_le_sq₀ hn hn').mp ((mul_le_mul_iff_right₀ hk').mp (hlow.trans_eq hs.symm))
  have hi := (sq_le_sq₀ hn' (add_nonneg (he.le.trans (hb.trans hp)) he.le)).mp
    ((mul_le_mul_iff_right₀ hk').mp (hs.trans_le hhigh))
  abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

def margin (d : Fin 3) : ℝ := if d = 1 then 77/100 else 36/100

theorem slack (d : Fin 3) :
    0 < margin d ∧ (5:ℝ)/10^6 ≤ (floor d:ℝ)/100 ∧
    (tol d:ℝ)/10^9 ≤ margin d * (5/10^6 * (2*((floor d:ℝ)/100)-5/10^6)) :=
  by fin_cases d <;> norm_num [margin,floor,tol]

def physX (d : Fin 3) (x : ℝ) := ax d x / 1000000
def physY (d : Fin 3) (y : ℝ) := byz d y / 1000000
def base (d : Fin 3) (x y : ℝ) := side d x y / 1000000

theorem denominator (d : Fin 3) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    margin d ≤ 1 - base d x y ^ 2 :=
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  by fin_cases d <;> norm_num [margin,base,side,ax,byz,Fin.ext_iff] <;>
       nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2, mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₁.1),
         mul_nonneg (sub_nonneg.mpr h₂.2) (sub_nonneg.mpr h₂.1)]

theorem scaled (d : Fin 3) (x y z m : ℝ) :
    square d x y z (m * 2^52) =
    ((1 - base d x y ^ 2) * m^2 -
      delta (physX d x) (physY d y) (physY d z)) * (32 * 2^104 * 1000000^3) :=
  by unfold square base delta physX physY disc; ring

theorem real_error (d : Fin 3) {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |√(delta (physX d x) (physY d y) (physY d z)) / √(1-base d x y ^ 2) - poly d x y z| ≤
      5/10^6 :=
  have hr := residual d hx hy hz
  have h₀ : (0:ℝ) < 32 * 2^104 * 1000000^3 := by norm_num
  have h := slack d
  bracket h.1 (denominator d hx hy) (by norm_num) h.2.1 (lower d hx hy hz) h.2.2
    (by rw [scaled,abs_mul,abs_of_pos h₀] at hr
        exact (mul_le_mul_iff_left₀ h₀).mp hr)

end T22.Price.Chart.Fit.Height
