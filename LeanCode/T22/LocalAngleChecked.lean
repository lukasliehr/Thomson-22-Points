import T22.LocalAngleOps
import T22.LocalAngleData

/-! The point of Kronecker substitution separates total degrees ≤34.
All differential remainders and their ℓ¹ costs are integers. -/
namespace T22.Strong.Model
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000

theorem h_size : h.cost ≤ 2^57 := by decide +kernel
theorem g_size : g.cost ≤ 2^57 := by decide +kernel
theorem r0_size : 40000000*r0.cost ≤ 2^54*4*200^3 := by decide +kernel
theorem r1_size : 40000000*r1.cost ≤ 2^54*4*200^3 := by decide +kernel
theorem r2_size : 40000000*r2.cost ≤ 2^54*4*200^3 := by decide +kernel
theorem e0_size : 8000000*e0.cost ≤ 2^54*4 := by decide +kernel
theorem e1_size : 10000000*e1.cost ≤ 2^54*4*200^2 := by decide +kernel
theorem e2_size : 10000000*e2.cost ≤ 2^54*4*200^2 := by decide +kernel
theorem change_size : 2000000*change.cost ≤ 2^54 := by decide +kernel

theorem off_eq : kCalc g 3 - 4 * rawCalc x0 y0 z0 = kCalc change 3 := by decide +kernel
theorem x_eq : xEq (kCalc h 3) (kCalc g 0) = kCalc e0 3 := by decide +kernel
theorem y_eq : yEq (aff x0) (aff y0) (aff z0) (kCalc h 3) (kCalc g 1) = kCalc e1 3 :=
  by decide +kernel
theorem z_eq : yEq (aff x0) (aff z0) (aff y0) (kCalc h 3) (kCalc g 2) = kCalc e2 3 :=
  by decide +kernel
theorem d0_eq : dEq (aff x0) (aff y0) (aff z0) (kCalc h 3) (kCalc h 0) = kCalc r0 3 :=
  by decide +kernel
theorem d1_eq : dEq (aff y0) (aff x0) (aff z0) (kCalc h 3) (kCalc h 1) = kCalc r1 3 :=
  by decide +kernel
theorem d2_eq : dEq (aff z0) (aff y0) (aff x0) (kCalc h 3) (kCalc h 2) = kCalc r2 3 :=
  by decide +kernel

end T22.Strong.Model
