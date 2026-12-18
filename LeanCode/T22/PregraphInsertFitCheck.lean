import T22.PregraphInsertFitCode

noncomputable section
namespace T22.Pregraph.Insert.Fit
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem fee_ledger (i : Fin 9) : (feeRest i).ValidFee 84 := by fin_cases i <;> decide +kernel
theorem inv_ledger (i : Fin 9) : (invRest i).ValidInv (err i) 1485 := by fin_cases i <;> decide +kernel
theorem inv_exact (i : Fin 9) : exactInv i = true := by fin_cases i <;> decide +kernel
theorem fee_exact (i : Fin 9) : exactFee i = true := by fin_cases i <;> decide +kernel

end T22.Pregraph.Insert.Fit
