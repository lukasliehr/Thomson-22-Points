import T22.DirectColumn

/-!
# The two-by-two trace correction in a signed-factor rank witness
The scalar tested by the kernel uses the upward and downward comparisons
already embedded in the support curves. No new real approximation is used.
-/
noncomputable section
namespace T22.Rank.Direct
open Matrix Finset Fast
open scoped Matrix


def M (x : ℕ) := realFactors (P x) * (realFactors (P x))ᵀ

variable {x : ℕ}

theorem trace_M (hx : valid x = true) :
    trace (M x) = ((first x 0 : ℝ) + first x 1) / 2^24 := by
  have h1 (k : Fin 2) : (first x k : ℝ) = pf x k k := by exact_mod_cast first_eq hx k
  rw [M,trace_mul_comm,trace_fin_two,small_gram,small_gram]
  simp only [← h1,Fin.val_zero, Fin.val_one,unit]
  ring

theorem trace_MM (hx : valid x = true) :
    trace (M x * M x) = ((first x 0 : ℝ)^2 + (first x 1:ℝ)^2 + 2*(cross x:ℝ)^2) / 2^48 := by
  have h1 (k : Fin 2) : (first x k : ℝ) = pf x k k := by exact_mod_cast first_eq hx k
  have h2 : (cross x:ℝ) = |(pf x 0 1:ℝ)| := by exact_mod_cast cross_eq hx
  have hs : (pf x).IsSymm :=
    (Matrix.transpose_mul (P x)ᵀ (P x)).trans (by rw [transpose_transpose]; rfl)
  have h3 : (pf x) 1 0 = pf x 0 1 := hs.apply 0 1
  let A := realFactors (P x)
  have e : trace (M x * M x) = trace ((Aᵀ*A) * (Aᵀ*A)) := by
    rw [M, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc Aᵀ A Aᵀ, Matrix.mul_assoc (Aᵀ*A) Aᵀ A]
  rw [e,trace_fin_two]
  simp only [A, Matrix.mul_apply (M := (realFactors (P x))ᵀ * realFactors (P x)),
    Fin.sum_univ_two,small_gram,h3,← h1,h2,sq_abs,Fin.val_zero,Fin.val_one,unit]
  ring

private theorem prod_trace {Y : Config} {D : Table} (hy : admissible Y) (hz : D.IsSymm) :
    trace (D * G Y) = trace D + 2 * pairs (fun i j => D i j * G Y i j) :=
  have hs : (G Y).IsSymm := gram_symm _
  calc
    _ = ∑ i, ∑ j, D i j * G Y i j :=
      sum_congr rfl fun i _ => by
        simp only [diag_apply, Matrix.mul_apply (M := D), hs.apply]
    _ = _ := by
      rw [split_sum _ (fun i j => by rw [hz.apply i j, hs.apply i j])]
      simp only [gram_one hy, mul_one, Matrix.trace, diag_apply]

theorem direct_bound {Y : Config} {p m : Label → Label → ℝ}
    (hy : admissible Y) (hS : supports Y (Z x) p m) (hT : trace (M x) ≤ 22) :
    pairs m + trace (Z x) - 22/2 - trace (M x * M x)/2 + (22-trace (M x))^2/6 ≤
      pairs p :=
  have hg : trace (G Y) = 22 := by simp [trace,gram_one hy,Label]
  have hg' : trace (G Y * G Y) = 22 + 2 * pairs (fun i j => (G Y i j)^2) :=
    by simpa only [hg,sq] using! prod_trace hy (D := G Y) (gram_symm _)
  have hz : (Z x).IsSymm := (gram_sym _).sub (gram_sym _)
  let a := (22-trace (M x))/3
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hT) (by norm_num)
  have he : 2 * trace (Z x * G Y) ≤ trace (G Y * G Y) + trace (M x * M x) +
      3*a^2 - 2*a*(trace (G Y) - trace (M x)) :=
    difference_bound (realFactors (P x)) (realFactors (N x)) (matrixOf Y) a ha
  by
    rw [prod_trace hy hz,hg',hg] at he
    unfold a at he
    linarith only [he,hS.total]

end T22.Rank.Direct

