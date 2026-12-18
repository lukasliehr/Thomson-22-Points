import T22.ParamSevenData
import T22.ForceValShares

/-! The five common chord estimates and the exact total from the four
triple multiplicities. -/
namespace T22.Seven
open ForceVal
set_option maxRecDepth 14000
set_option maxHeartbeats 0
set_option Elab.async false

theorem radial : eight.RadialOK eightBits := by
  intro k
  fin_cases k <;> constructor <;> decide +kernel

theorem bound : 185.28753615 < (eight.income:ℝ)/(2^48*10^10) := by
  have h : eight.income = 521545776221982060000000000 := by decide +kernel
  norm_num [h]

end T22.Seven
#print axioms T22.Seven.radial
#print axioms T22.Seven.bound
