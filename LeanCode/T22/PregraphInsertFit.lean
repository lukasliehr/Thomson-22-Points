import T22.PregraphInsertFitCheck
import T22.PregraphInsertFitSound

/-! Dyadic lower fees of degree sixteen and inverse curves of degree
fifteen, with the truncation and rounding errors checked uniformly. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit

theorem fit (i : Fin 9) (t : ℝ) (h : (span i).contains t) :
    poly (lower i) (coord i t) ≤ rowInsert.pair ⟨key i,t⟩ ∧
    |poly (inv i) (coord i t) - (rowInsert.inv (key i)).approx ⟨key i,t⟩| ≤
      (err i:ℝ)/2^56 :=
  have H := evaluate i t h (fee_exact i) (inv_exact i) (fee_ledger i) (inv_ledger i)
  ⟨sub_nonneg.mp H.1,H.2.2⟩

theorem fee_sharp (i : Fin 9) (t : ℝ) (h : (span i).contains t) :
    rowInsert.pair ⟨key i,t⟩ - poly (lower i) (coord i t) ≤ 84/10^12 :=
  (evaluate i t h (fee_exact i) (inv_exact i) (fee_ledger i) (inv_ledger i)).2.1

theorem inv_sharp (i : Fin 9) : (err i:ℝ)/2^56 ≤ 1485/10^12 :=
  (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
    (by exact_mod_cast (inv_ledger i).2.2)

theorem fee_loss (i : Fin 9) (t : ℝ) (h : (span i).contains t) :
    rowInsert.pair ⟨key i,t⟩ - poly (lower i) (coord i t) ≤ 12/10^8 :=
  (fee_sharp i t h).trans (by norm_num)

theorem inv_loss (i : Fin 9) : (err i:ℝ)/2^56 ≤ 4/10^9 :=
  (inv_sharp i).trans (by norm_num)

end T22.Pregraph.Insert.Fit
#print axioms T22.Pregraph.Insert.Fit.fit
