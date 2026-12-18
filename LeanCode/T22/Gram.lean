import T22.Spectrum

noncomputable section
open scoped RealInnerProductSpace
namespace T22
namespace Spectrum

set_option maxHeartbeats 2000000

theorem repr_P (s : ℝ) (i : Fin 22) : P s i = atRow s (rows i) := by
  fin_cases i <;> norm_num [P, rows, atRow, u, v]

theorem gram (s : ℝ) (i j : Fin 22) :
    ⟪P s i, P s j⟫ = value s (code (i,j)) := by
  simp [repr_P, atRow, PiLp.inner_apply, Fin.sum_univ_three, code, value, dot, pow_add]
  ring

end Spectrum
end T22
