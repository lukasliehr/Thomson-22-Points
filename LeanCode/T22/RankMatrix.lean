import T22.RankProject

/-!
# Rank certificates via a change of coordinates
The matrix denoted by `B` below is the matrix V in Section 5. Scaling the
row bounds by the lower bound g allows certificates with rounded-up ratios.
-/
noncomputable section
namespace T22.Rank
open scoped Matrix
open Matrix Finset

variable {B T : Table} {g : ℝ} {a : Label → ℝ}

theorem change_basis (hg : 0 < g) (hB : PosSemidef (B * Bᵀ - g • (1 : Table))) (Y : Points) :
    ∃ A : Points, Y = Bᵀ * A :=
  have hpd : PosDef (B * Bᵀ) := by
    simpa only [add_sub_cancel] using!
      ((PosDef.one (n := Label) (R := ℝ)).smul hg).add_posSemidef hB
  have hu : IsUnit (B * Bᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hn : B.det * Bᵀ.det ≠ 0 := fun h => hu.ne_zero ((Matrix.det_mul B Bᵀ).trans h)
  have hd : IsUnit Bᵀ.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hn)
  ⟨Bᵀ⁻¹ * Y, by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]⟩

private theorem trace_comp (A : Points) (K : Matrix (Fin 3) (Fin 3) ℝ) (hK : PosSemidef K) :
    0 ≤ trace ((Aᵀ * A) * K) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, trace_mul_cycle A K Aᵀ] using!
    (hK.mul_mul_conjTranspose_same A).trace_nonneg

private theorem trace_gram_cycle (A : Points) :
    trace ((A * Aᵀ) * (A * Aᵀ)) = trace ((Aᵀ * A) * (Aᵀ * A)) := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc Aᵀ A Aᵀ,
      Matrix.mul_assoc (Aᵀ * A) Aᵀ A]

private theorem trace_mono (U A Y : Points)
    (hK : PosSemidef (Yᵀ * Y - g • (Aᵀ * A))) :
    g * trace ((Uᵀ * U) * (Aᵀ * A)) ≤ trace ((Uᵀ * U) * (Yᵀ * Y)) :=
  have ht := trace_comp U _ hK
  by simpa only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
      sub_nonneg] using! ht

theorem frob_change (hg : 0 < g) (hB : PosSemidef (B * Bᵀ - g • (1 : Table)))
    (A Y : Points) (he : Y = Bᵀ * A) :
    g^2 * trace ((A * Aᵀ) * (A * Aᵀ)) ≤ trace ((Y * Yᵀ) * (Y * Yᵀ)) :=
  have hK : PosSemidef (Yᵀ * Y - g • (Aᵀ * A)) := by
    simpa only [he, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc] using! hB.conjTranspose_mul_mul_same A
  calc
    _ = g * (g * trace ((Aᵀ * A) * (Aᵀ * A))) := by rw [trace_gram_cycle, sq, mul_assoc]
    _ ≤ g * trace ((Aᵀ * A) * (Yᵀ * Y)) := mul_le_mul_of_nonneg_left (trace_mono A A Y hK) hg.le
    _ = g * trace ((Yᵀ * Y) * (Aᵀ * A)) := by rw [trace_mul_comm]
    _ ≤ trace ((Yᵀ * Y) * (Yᵀ * Y)) := trace_mono Y A Y hK
    _ = _ := (trace_gram_cycle Y).symm

theorem trace_change (hD : PosSemidef (g • diagonal a - B * T * Bᵀ))
    (A Y : Points) (he : Y = Bᵀ * A) :
    trace (T * (Y * Yᵀ)) ≤ g * trace (diagonal a * (A * Aᵀ)) :=
  have ht : trace (Aᵀ * (B * T * Bᵀ) * A) ≤ g * trace (Aᵀ * diagonal a * A) := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, sub_nonneg] using!
      (hD.conjTranspose_mul_mul_same A).trace_nonneg
  have h1 : trace (T * (Y * Yᵀ)) = trace (Aᵀ * (B * T * Bᵀ) * A) := by
    rw [trace_mul_cycle', he, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : trace (diagonal a * (A * Aᵀ)) = trace (Aᵀ * diagonal a * A) := by
    rw [trace_mul_cycle', Matrix.mul_assoc]
  by rw [h1, h2]; exact ht

/-- A single rank-three trace estimate. Only the two semidefinite
inequalities of Section 5 are needed from the change-of-basis witness. -/
theorem trace_bound (hg : 0 < g) (hB : PosSemidef (B * Bᵀ - g • (1 : Table)))
    (hD : PosSemidef (g • diagonal a - B * T * Bᵀ)) {τ : ℝ} (ht : 0 ≤ τ) (Y : Points) :
    2 * trace (T * (Y * Yᵀ)) ≤ trace ((Y * Yᵀ) * (Y * Yᵀ)) + top (fun i => a i^2) τ :=
  let ⟨A, he⟩ := change_basis hg hB Y
  have hb := frob_change hg hB A Y he
  have hd := trace_change hD A Y he
  have hr := rank_three A a g ht
  by linarith only [hb,hd,hr]

end T22.Rank
