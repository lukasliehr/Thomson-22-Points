import T22.Basic

/-! Seventeen inner products and their multiplicities, in the order of Table 1. -/
noncomputable section
namespace T22

def reduced (s : ℝ) : ℝ :=
  let u := (Real.sqrt (2 + s ^ 2))⁻¹
  let v := (Real.sqrt 3)⁻¹
  let f := fun t : ℝ => (Real.sqrt (2 - 2 * t))⁻¹
  3 * f (-1) + 12 * f 0 + 6 * f (-1 / 3) +
  12 * f v + 12 * f (-v) +
  24 * f u + 24 * f (-u) + 12 * f (s * u) + 12 * f (-(s * u)) +
  12 * f (-(2 + s) * u * v) + 12 * f ((2 - s) * u * v) + 24 * f (s * u * v) +
  6 * f ((s ^ 2 - 2) * u ^ 2) + 12 * f (-(s ^ 2) * u ^ 2) +
  12 * f ((1 + 2 * s) * u ^ 2) + 12 * f ((1 - 2 * s) * u ^ 2) + 24 * f (-(u ^ 2))

end T22
