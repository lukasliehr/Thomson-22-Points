import T22.TightFitCheck
import T22.TightFitSound

/-! Dyadic lower fees of degree sixteen and inverse curves of degree
fifteen, with the truncation and rounding errors checked uniformly. -/
noncomputable section
namespace T22.TightCnt.Fit

theorem fit (i : Fin 5) (t : ℝ) (h : (span i).contains t) :
    poly (lower i) (coord i t) ≤ rowTight.pair ⟨key i,t⟩ ∧
    |poly (inv i) (coord i t) - (rowTight.inv (key i)).approx ⟨key i,t⟩| ≤
      (err i:ℝ)/2^56 :=
  have H := evaluate i t h (fee_exact i) (inv_exact i) (fee_ledger i) (inv_ledger i)
  ⟨sub_nonneg.mp H.1,H.2.2⟩

theorem fee_loss (i : Fin 5) (t : ℝ) (h : (span i).contains t) :
    rowTight.pair ⟨key i,t⟩ - poly (lower i) (coord i t) ≤ 12/10^8 :=
  (evaluate i t h (fee_exact i) (inv_exact i) (fee_ledger i) (inv_ledger i)).2.1

theorem inv_loss (i : Fin 5) : (err i:ℝ)/2^56 ≤ 4/10^9 :=
  (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
    (by exact_mod_cast (inv_ledger i).2.2)

end T22.TightCnt.Fit
#print axioms T22.TightCnt.Fit.fit
