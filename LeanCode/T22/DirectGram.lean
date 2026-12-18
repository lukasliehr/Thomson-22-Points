import T22.DirectSpace

/-!
# A rank correction using two signed Gram factors
The columns generating the positive part can point in arbitrary
directions. Their components perpendicular to the target span do not
reduce the lower bound.
-/
noncomputable section
namespace T22.Rank.Direct
open Matrix Finset
open scoped Matrix

theorem gram_sym {n : ℕ} (A : Factors n) : (A * Aᵀ).IsSymm :=
  (Matrix.transpose_mul A Aᵀ).trans (by rw [transpose_transpose])

theorem frobenius_eq {D : Table} (hs : D.IsSymm) :
    ∑ i, ‖col D i‖^2 = trace (D * D) :=
  (gram_trace D).symm.trans (by rw [hs.eq])

theorem gap (A : Points) {n : ℕ} (P : Factors n) (a : ℝ) (ha : 0 ≤ a) :
    2*a*(trace (A * Aᵀ) - trace (P * Pᵀ)) ≤ 3*a^2 +
      trace ((A * Aᵀ - P * Pᵀ) * (A * Aᵀ - P * Pᵀ)) := by
  have ht := budget A (A * Aᵀ - P * Pᵀ) a
  rw [moment_diff, projected_eq, frobenius_eq ((gram_sym A).sub (gram_sym P))] at ht
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (projected_le A P) _)
    (mul_nonneg (by norm_num) ha)).trans ht

theorem drop {n : ℕ} (N : Factors n) (A : Points) :
    0 ≤ trace ((N * Nᵀ) * (A * Aᵀ)) :=
  have hn : PosSemidef (N * Nᵀ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using! posSemidef_self_mul_conjTranspose N
  have hm := (hn.conjTranspose_mul_mul_same A).trace_nonneg
  by
    rw [trace_mul_cycle', ← Matrix.mul_assoc]
    simpa only [conjTranspose_eq_transpose_of_trivial] using! hm

theorem difference_bound {p n : ℕ} (P : Factors p) (N : Factors n) (A : Points)
    (a : ℝ) (ha : 0 ≤ a) :
    2 * trace ((P*Pᵀ - N*Nᵀ) * (A*Aᵀ)) ≤ trace ((A*Aᵀ)*(A*Aᵀ)) +
      trace ((P*Pᵀ)*(P*Pᵀ)) + 3*a^2 - 2*a*(trace (A*Aᵀ) - trace (P*Pᵀ)) := by
  have ht := gap A P a ha
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    trace_mul_comm (A*Aᵀ) (P*Pᵀ)] at ht
  rw [Matrix.sub_mul, trace_sub]
  linarith only [ht,drop N A]

end T22.Rank.Direct

