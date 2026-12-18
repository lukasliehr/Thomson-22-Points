import T22.FaceCells
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Face

theorem positive_support {t : ℝ} {v : V} {c : ℝ} (hv : v ≠ 0)
    (hs : ∀ i, ⟪v, P t i⟫ ≤ c) : 0 < c :=
  have H (i : Label) : v 0 * P t i 0 + v 1 * P t i 1 + v 2 * P t i 2 ≤ c :=
    (inner_xyz _ _).symm.trans_le (hs i)
  have hx : v 0 * 1 + v 1 * 0 + v 2 * 0 ≤ c := H 0
  have hx' : v 0 * -1 + v 1 * 0 + v 2 * 0 ≤ c := H 3
  have hy : v 0 * 0 + v 1 * 1 + v 2 * 0 ≤ c := H 6
  have hy' : v 0 * 0 + v 1 * -1 + v 2 * 0 ≤ c := H 11
  have hz : v 0 * 0 + v 1 * 0 + v 2 * 1 ≤ c := H 17
  have hz' : v 0 * 0 + v 1 * 0 + v 2 * -1 ≤ c := H 7
  lt_of_not_ge fun hc =>
    have h0 : v 0 = 0 := by linarith only [hx,hx',hc]
    have h1 : v 1 = 0 := by linarith only [hy,hy',hc]
    have h2 : v 2 = 0 := by linarith only [hz,hz',hc]
    hv (PiLp.ext fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact h2)

end T22.Face
