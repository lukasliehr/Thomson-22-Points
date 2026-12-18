import T22.RankEnergy
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Rank comparison by a difference of Gram factors
Let G = Y Yᵀ and M = P Pᵀ. The columns of P need not belong to
the column space of Y. Bessel's inequality handles the mismatch.
-/
noncomputable section
namespace T22.Rank.Direct
open Finset Matrix
open scoped RealInnerProductSpace Matrix

variable {n : ℕ}
abbrev Factors (n : ℕ) := Matrix Label (Fin n) ℝ

def col (A : Factors n) (k : Fin n) : Col := WithLp.toLp 2 fun i => A i k

def basis (A : Points) (k : Fin (Module.finrank ℝ (space A))) : Col :=
  (stdOrthonormalBasis ℝ (space A) k : Col)

theorem normal (A : Points) : Orthonormal ℝ (basis A) :=
  (stdOrthonormalBasis ℝ (space A)).orthonormal.comp_linearIsometry (space A).subtypeₗᵢ

theorem in_space (A : Points) (i : Fin 3) : col A i ∈ space A := by
  refine ⟨EuclideanSpace.single i 1, ?_⟩
  ext k
  simp [col, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

theorem dot (a b : Col) : ⟪a,b⟫ = ∑ i, a i * b i := by
  simp [PiLp.inner_apply, mul_comm]

def moment (A : Points) (D : Table) :=
  ∑ k, ∑ i, (basis A k) i * ⟪basis A k, col D i⟫

theorem of_gram (A : Points) (P : Factors n) :
    moment A (P * Pᵀ) = ∑ j, ∑ k, ⟪basis A k,col P j⟫^2 :=
  have inner (k : Fin (Module.finrank ℝ (space A))) (i : Label) :
      ⟪basis A k, col (P * Pᵀ) i⟫ = ∑ j, ⟪basis A k, col P j⟫ * P i j := by
    simp only [dot, col, Matrix.mul_apply, transpose_apply, mul_sum, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  by
    simp only [moment, inner, mul_sum]
    rw [sum_comm (f := fun j k => ⟪basis A k,col P j⟫^2)]
    exact sum_congr rfl fun k _ => by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by
        rw [sq, dot, mul_sum]
        simp only [col, mul_left_comm]

theorem col_norm (P : Factors n) (j : Fin n) :
    ‖col P j‖^2 = ∑ i, (P i j)^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rfl

theorem gram_trace (P : Factors n) :
    trace (P * Pᵀ) = ∑ j, ‖col P j‖^2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, col_norm]
  simp only [sq]
  exact sum_comm

theorem projected_le (A : Points) (P : Factors n) :
    moment A (P * Pᵀ) ≤ trace (P * Pᵀ) := by
  rw [of_gram, gram_trace]
  exact sum_le_sum fun j _ => by
    simpa only [Real.norm_eq_abs,sq_abs] using!
      (normal A).sum_inner_products_le (s := univ) (col P j)

theorem projected_eq (A : Points) :
    moment A (A * Aᵀ) = trace (A * Aᵀ) := by
  rw [of_gram,gram_trace]
  exact sum_congr rfl fun j _ =>
    (stdOrthonormalBasis ℝ (space A)).sum_sq_inner_right ⟨col A j,in_space A j⟩

theorem moment_diff (A : Points) (F G : Table) :
    moment A (F - G) = moment A F - moment A G := by
  simp only [moment,dot,col,Matrix.sub_apply,mul_sub,sum_sub_distrib]

theorem budget (A : Points) (D : Table) (s : ℝ) :
    2 * s * moment A D ≤ 3*s^2 + ∑ i, ‖col D i‖^2 :=
  have step (i : Label) (k : Fin (Module.finrank ℝ (space A))) :
      2*s*((basis A k) i * ⟪basis A k,col D i⟫) ≤
      (basis A k i)^2 * s^2 + ⟪basis A k,col D i⟫^2 := by
    linarith only [sq_nonneg (basis A k i * s - ⟪basis A k,col D i⟫)]
  have hn := normal A
  have hd : ((Module.finrank ℝ (space A)):ℝ) ≤ 3 := by exact_mod_cast dim_space A
  have hm : (∑ k, ∑ i, (basis A k i)^2 * s^2) ≤ 3*s^2 := by
    simp only [← sum_mul, show ∀ k, ∑ i, (basis A k i)^2 = 1 from fun k =>
      by simpa [Real.norm_eq_abs,hn.1 k] using (EuclideanSpace.norm_sq_eq (basis A k)).symm]
    simpa using! mul_le_mul_of_nonneg_right hd (sq_nonneg s)
  have hb : (∑ k, ∑ i, ⟪basis A k,col D i⟫^2) ≤ ∑ i, ‖col D i‖^2 := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => by simpa only [Real.norm_eq_abs,sq_abs] using! hn.sum_inner_products_le (s := univ) (col D i)
  by
    simp only [moment,mul_sum]
    exact (sum_le_sum fun k _ => sum_le_sum fun i _ => step i k).trans
      (by simp only [sum_add_distrib]; exact add_le_add hm hb)

end T22.Rank.Direct

