import T22.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Section 5, the rank-three correction
An orthonormal basis of the column space supplies the diagonal weights of
the projection. Bessel bounds each individual weight. The sum of the weights
is the dimension, at most three even when the columns are dependent.
-/
noncomputable section
namespace T22.Rank
open scoped RealInnerProductSpace Matrix
open Matrix Finset

abbrev Label := Fin 22
abbrev Col := EuclideanSpace ℝ Label
abbrev Points := Matrix Label (Fin 3) ℝ
abbrev Table := Matrix Label Label ℝ

variable (W : Submodule ℝ Col)

def weight (i : Label) : ℝ :=
  ∑ k, ((stdOrthonormalBasis ℝ W k : Col) i)^2

theorem weight_nonneg (i : Label) : 0 ≤ weight W i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem weight_le_one (i : Label) : weight W i ≤ 1 :=
  let b := stdOrthonormalBasis ℝ W
  have hv := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  by simpa [weight, b, EuclideanSpace.inner_single_right, Real.norm_eq_abs] using!
       hv.sum_inner_products_le (s := univ) (EuclideanSpace.single i (1 : ℝ))

theorem weight_sum : ∑ i, weight W i = (Module.finrank ℝ W : ℝ) :=
  let b := stdOrthonormalBasis ℝ W
  have ht (k) : ∑ i, ((b k : Col) i)^2 = 1 := by
    simpa [Real.norm_eq_abs, Submodule.norm_coe, b.norm_eq_one] using (EuclideanSpace.norm_sq_eq (b k : Col)).symm
  calc
    _ = ∑ k, ∑ i, ((b k : Col) i)^2 := sum_comm
    _ = _ := by simp [ht]

private theorem coord_repr (x : W) (i : Label) :
    (x : Col) i = ∑ k, ⟪stdOrthonormalBasis ℝ W k, x⟫ * ((stdOrthonormalBasis ℝ W k : Col) i) :=
  let q := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Label => ℝ) i
  let b := stdOrthonormalBasis ℝ W
  have ht := congrArg (fun v : W => q (v : Col)) (b.sum_repr' x).symm
  by simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul] using! ht

private theorem complete_square (d a x y : ℝ) :
    2 * d * a * (x*y) ≤ d^2*x^2 + a^2*y^2 := by
  linarith only [sq_nonneg (d*x - a*y)]

theorem projected_bound (x : W) (i : Label) (d a : ℝ) :
    2 * d * a * (x : Col) i ≤ d^2 * ‖x‖^2 + a^2 * weight W i := by
  rw [coord_repr W x i, ← (stdOrthonormalBasis ℝ W).sum_sq_inner_right x, weight,
      mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun k _ => complete_square _ _ _ _

/-- Choosing the third largest value as the threshold gives exactly the
sum of the three largest scores. Every nonnegative threshold is sound. -/
def top (s : Label → ℝ) (τ : ℝ) : ℝ := 3 * τ + ∑ i, max 0 (s i - τ)

theorem top_bound (hw : Module.finrank ℝ W ≤ 3) (s : Label → ℝ) {τ : ℝ} (ht : 0 ≤ τ) :
    ∑ i, s i * weight W i ≤ top s τ :=
  have hsum : ∑ i, weight W i ≤ 3 := (weight_sum W).trans_le (by exact_mod_cast hw)
  have step (i : Label) :
      s i * weight W i ≤ τ * weight W i + max 0 (s i - τ) :=
    have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 (s i - τ)) (weight_nonneg W i)
    have h2 := mul_le_mul_of_nonneg_left (weight_le_one W i) (le_max_left 0 (s i - τ))
    by linarith only [h1,h2]
  calc
    _ ≤ ∑ i, (τ * weight W i + max 0 (s i - τ)) := sum_le_sum fun i _ => step i
    _ = τ * (∑ i, weight W i) + ∑ i, max 0 (s i - τ) := by rw [sum_add_distrib, ← mul_sum]
    _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_left hsum ht).trans_eq (mul_comm τ 3)) le_rfl

def space (A : Points) : Submodule ℝ Col := LinearMap.range A.toEuclideanLin

theorem dim_space (A : Points) : Module.finrank ℝ (space A) ≤ 3 := by
  simpa [space, finrank_euclideanSpace] using! A.toEuclideanLin.finrank_range_le

def gramCol (A : Points) (i : Label) : space A :=
  ⟨A.toEuclideanLin (WithLp.toLp 2 (A i)), ⟨_,rfl⟩⟩

theorem gramCol_coord (A : Points) (i j : Label) :
    (gramCol A i : Col) j = (A * Aᵀ) j i := by
  simp [gramCol, Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem gram_symm (A : Points) : (A * Aᵀ).IsSymm :=
  (Matrix.transpose_mul A Aᵀ).trans (by rw [transpose_transpose])

theorem gramCol_norm (A : Points) :
    ∑ i, ‖gramCol A i‖^2 = trace ((A * Aᵀ) * (A * Aᵀ)) := by
  simp only [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq, gramCol_coord, Real.norm_eq_abs,
    sq_abs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := A * Aᵀ)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by rw [(gram_symm A).apply i j, sq]


/-- The correction using the three largest positive diagonal coefficients.
The proof completes squares in the orthonormal basis, avoiding division
by the Frobenius norm, even when all three columns vanish. -/
theorem rank_three (A : Points) (a : Label → ℝ) (d : ℝ) {τ : ℝ} (ht : 0 ≤ τ) :
    2 * d * trace (diagonal a * (A * Aᵀ)) ≤
      d^2 * trace ((A * Aᵀ) * (A * Aᵀ)) + top (fun i => a i ^ 2) τ :=
  have ht' : trace (diagonal a * (A * Aᵀ)) = ∑ i, a i * (A * Aᵀ) i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  calc
    _ = ∑ i, 2 * d * a i * (gramCol A i : Col) i := by
      simp only [ht', mul_sum, gramCol_coord, mul_assoc]
    _ ≤ ∑ i, (d^2 * ‖gramCol A i‖^2 + a i ^ 2 * weight (space A) i) :=
      sum_le_sum fun i _ => projected_bound (space A) _ _ _ _
    _ = d^2 * trace ((A * Aᵀ) * (A * Aᵀ)) + ∑ i, a i ^ 2 * weight (space A) i := by
      rw [sum_add_distrib, ← mul_sum, gramCol_norm]
    _ ≤ _ := add_le_add le_rfl (top_bound (space A) (dim_space A) (fun i => a i ^ 2) ht)

end T22.Rank
