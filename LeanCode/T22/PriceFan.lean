import T22.PriceAdjusted
import T22.LocalStrongAngles

/-! Oriented face angles of a completed mesh. For an inserted edge the
minimum dot product is only 0.334978. The secant estimate below handles
that wider interval and still separates distinct azimuths. -/
noncomputable section
namespace T22.Price
open FaceDraw Rank.Labels Strong
open scoped RealInnerProductSpace

structure Fan (Y : Config) (q : ℕ) : Prop where
  proper {i j k} : face q i j k = true → vol (Y i) (Y j) (Y k) ≠ 0
  opposite {i j k l} : face q i j k = true → face q i j l = true → k ≠ l →
    vol (Y i) (Y j) (Y k) * vol (Y i) (Y j) (Y l) < 0
  sector {i j k m} : face q i j k = true → edge q i m = true →
    0 < vol (Y i) (Y j) (Y k) → 0 < vol (Y i) (Y j) (Y m) →
    0 < vol (Y i) (Y m) (Y k) → False

namespace Fan
open Real Finset Drawing.Angle Strong.Polar

variable {Y : Config} {q : ℕ} {k i j m : Fin 22}

def Clip (t : ℝ) := 0.334978 ≤ t ∧ t ≤ 0.795

theorem clip (s : Census.State Y q) (e : edge q k i = true) : Clip ⟪Y k,Y i⟫ :=
  ⟨s.edgeLo _ _ e,s.cap _ _ (different e)⟩

theorem line {x : ℝ} (h : Clip x) : 1.18-0.725*x ≤ rad x :=
  le_sqrt_of_sq_le (by linarith only [h.1,h.2,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)])

theorem positive {x : ℝ} (h : Clip x) : 0 < rad x :=
  lt_of_lt_of_le (by linarith only [h.2]) (line h)

theorem separation {x y : ℝ} (h : Clip x) (g : Clip y) :
    0.795 < x*y+rad x*rad y :=
  have hr := mul_le_mul (line h) (line g) (by linarith only [g.2]) (positive h).le
  by linarith only [hr,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr g.1),
    mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr g.2)]

theorem sin_edge (s : Census.State Y q) (c : Chart Y k)
    (hi : edge q k i = true) (hj : edge q k j = true) :
    0 < vol (Y k) (Y i) (Y j) ↔ 0 < sin (c.φ j-c.φ i) :=
  have a := mul_pos (positive (clip s hi)) (positive (clip s hj))
  have b := abs_pos.mpr c.ne
  by rw [← mul_pos_iff_of_pos_left b,c.sinlaw,mul_pos_iff_of_pos_left a]

theorem distinct_edge (s : Census.State Y q) (c : Chart Y k)
    (hi : edge q k i = true) (hj : edge q k j = true) (hne : i ≠ j) : c.φ i ≠ c.φ j :=
  fun e =>
    have he := c.coslaw i j
    (s.cap i j hne).not_gt ((separation (clip s hi) (clip s hj)).trans_eq
      (by simpa only [e,sub_self,prodAt,cos_zero,mul_one] using he.symm))

end Fan
end T22.Price
