import T22.ChartSideKernel

namespace T22.Price.Chart.Fit.Side
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000
set_option Elab.async false

theorem strong (i : Fin 8) : cells false i = true := by
  fin_cases i <;> decide +kernel
theorem weak (i : Fin 6) : cells true i = true := by
  fin_cases i <;> decide +kernel
theorem scalar₀ (i : Fin 8) (d : Bool) :
    scalar (line false false i) (coeff false false i d) d := by
  fin_cases i <;> cases d <;> decide +kernel

theorem scalar₁ (i : Fin 6) (d : Bool) :
    scalar (line true false i) (coeff true false i d) d := by
  fin_cases i <;> cases d <;> decide +kernel

theorem scalar₂ (i : Fin 12) (d : Bool) :
    scalar (line false true i) (coeff false true i d) d := by
  fin_cases i <;> cases d <;> decide +kernel

end T22.Price.Chart.Fit.Side
