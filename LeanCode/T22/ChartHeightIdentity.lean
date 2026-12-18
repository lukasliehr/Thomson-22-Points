import T22.ChartHeightBd
import T22.LocalAngleProof
import T22.ChartHeightCase0
import T22.ChartHeightCase1
import T22.ChartHeightCase2

noncomputable section
namespace T22.Price.Chart.Fit.Height
open Finset MvPolynomial
open CAP.Wsos (Poly Bd ev tV)

theorem size (d : Fin 3) : checks d := by
  fin_cases d
  · exact size0
  · exact size1
  · exact size2

theorem exact_test (d : Fin 3) : ok d := by
  fin_cases d
  · exact exact0
  · exact exact1
  · exact exact2

private theorem shifted (n : ℕ) : (2:ℤ)^n = (↑(1 <<< n:ℕ):ℤ) := by
  rw [Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]

theorem ev0 : ev params (X 0:Poly) = arg0 := by rw [ev,eval_X]; exact shifted 320
theorem ev1 : ev params (X 1:Poly) = arg1 := by rw [ev,eval_X]; exact shifted 8000
theorem ev2 : ev params (X 2:Poly) = arg2 := by rw [ev,eval_X]; exact shifted 200000

theorem identity (d : Fin 3) (x y z : ℝ) :
    square d x y z ((model d).val x y z) = (error d).val x y z :=
  have eq : square d (X 0) (X 1) (X 2) ((model d).val (X 0) (X 1) (X 2)) =
      (error d).val (X 0:Poly) (X 1) (X 2) :=
    eq_of_test (square_bd d (size d).1) (error_bd d (size d).2.1)
      (square_rect d) (tensor_rect (error d) 24 le_rfl) (by
        simp only [map_square,Tensor.map_val,ev0,ev1,ev2,← Tensor.calc_eq]
        exact exact_test d)
  by simpa only [map_square,Tensor.map_val,Strong.Model.sample0,
       Strong.Model.sample1,Strong.Model.sample2] using
      congrArg (Strong.Model.sample x y z) eq

end T22.Price.Chart.Fit.Height
