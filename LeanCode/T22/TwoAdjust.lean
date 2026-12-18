import T22.TwoGuard

/-! Replace all Coulomb factors in the marked inequality with three
shared radial charts. The extra loss is at most 10⁻⁸ at each endpoint. -/
noncomputable section
namespace T22.Two
open ForceBern ForcePlain
variable {w : Witness} {i j : Index} {t a b v : ℝ}

theorem plain_le (hw : w ∈ witnesses) (hr : Rates w)
    (ht : Allowed 2 t) (ha : Allowed i a) (hb : Allowed j b) (hd : 0 ≤ det t a b) :
    plain w 2 i j t a b ≤ slack w t a b :=
  have hxy := work_upper hw hr ht ha hd
  have hyz := work_upper hw hr ha hb (hd.trans_eq (ForceCross.det_rotate _ _ _))
  have hzx := work_upper hw hr hb ht (hd.trans_eq (ForceCross.det_rotate _ _ _).symm)
  by
    unfold slack plain
    linarith only [hxy,hyz,hzx,(hr 2 t ht).1,(hr i a ha).1,(hr j b hb).1]

theorem radical_bound (ht : t ∈ interval) (hv : v^2 = det t a b) : |v| ≤ 1 := by
  have h1 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,hv,det]
  linarith only [sq_nonneg t, sq_nonneg (a-t*b),
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg b)]

theorem link (ht : t ∈ interval) : (1+t)*f t/20 = (2*(1-t^2)/20) * f t ^ 3 := by
  have hp : 0 < 2 - 2*t := by linarith [ht.2]
  have h := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.mpr hp).ne'
  rw [f]
  generalize Real.sqrt (2 - 2*t) = r at h hn ⊢
  field_simp
  rw [h]
  ring

def adjustP (w : Witness) (i j : Index) (t a b χ : ℝ) :=
  ((w.opening:ℝ)/2^52) * ((b-t*a)*slope i a + (a-t*b)*slope j b +
    2*(1-t^2)/20*slope 2 t) + ((w.charge:ℝ)/2^52) * (χ - 1/20) - 1/10^8

def adjustQ (w : Witness) (i j : Index) (a b : ℝ) :=
  ((w.normal:ℝ)/2^52 * base w) * (slope i a + slope j b)

theorem adjust_le (hw : w ∈ witnesses) (hr : Rates w)
    (ht : Allowed 2 t) (ha : Allowed i a) (hb : Allowed j b) (hv : v^2 = det t a b) (χ : ℝ) :
    adjustP w i j t a b χ + v * adjustQ w i j a b ≤ adjust w t a b v χ := by
  have hd := (sq_nonneg v).trans_eq hv
  have e : t ∈ interval := subset ht
  have hb₁ := gram_abs e hd
  have ha₁ := gram_abs e (hd.trans_eq (show det t a b = det t b a by unfold det; ring))
  have ht₁ : |2*(1-t^2)/20| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [e.1,e.2]
  have hp := radical_bound e hv
  obtain ⟨ho,hn⟩ := small_coeff w hw
  have h1 := ForceCross.scalar_product hb₁ ho (accuracy hr ha)
  have h2 := ForceCross.scalar_product ha₁ ho (accuracy hr hb)
  have h3 := ForceCross.scalar_product ht₁ ho (accuracy hr ht)
  have h4 := ForceCross.scalar_product hp hn (accuracy hr ha)
  have h5 := ForceCross.scalar_product hp hn (accuracy hr hb)
  unfold adjustP adjustQ adjust aperture vertical
  rw [link e]
  linarith only [h1,h2,h3,h4,h5]

end T22.Two
