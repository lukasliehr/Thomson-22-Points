import T22.TightFitCode

noncomputable section
namespace T22.TightCnt.Fit
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem fee_ledger (i : Fin 5) : (feeRest i).ValidFee := by fin_cases i <;> decide +kernel
theorem inv_ledger (i : Fin 5) : (invRest i).ValidInv (err i) := by fin_cases i <;> decide +kernel
theorem inv_exact (i : Fin 5) : exactInv i = true := by fin_cases i <;> decide +kernel
theorem fee_exact (i : Fin 5) : exactFee i = true := by fin_cases i <;> decide +kernel

end T22.TightCnt.Fit
