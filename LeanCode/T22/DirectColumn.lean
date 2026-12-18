import T22.DirectSigns
import T22.RankWitness

/-! Exact columns of the small positive factor and the trace corrections. -/
noncomputable section
namespace T22.Rank.Direct
open CAP CAP.PSD Finset Matrix Fast
open scoped Matrix
variable {x : ℕ}

theorem value_lt (hx : valid x = true) (i j : Label) : value x i j < 2^32 :=
  code_lt (row_ok hx i.isLt) (good_flip (row_ok hx j.isLt)) (by decide) (by decide)

theorem column_eq (hx : valid x = true) (k : Fin 2) (i : Label) :
    comp (colWord x k) i = P x i k :=
  have hc (j) (hj : j < 22) : column x k j < 2^w :=
    ((row_ok hx hj).2 k (by omega)).trans_lt (by decide)
  by rw [comp,colWord_eq,slot_packSum _ _ _ hc _ i.isLt]; rfl

def pf (x : ℕ) := (P x)ᵀ * P x

theorem pf_eq (hx : valid x = true) (k l : Fin 2) :
    (code 22 (colWord x k) (colWord x l) : ℤ) - Bin.biasZ = pf x k l := by
  rw [code_eq (col_good hx (by omega)) (col_good hx (by omega)) (by decide) (by decide),
    product, ← Fin.sum_univ_eq_sum_range, pf, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [column_eq hx, column_eq hx]; rfl

theorem first_eq (hx : valid x = true) (k : Fin 2) :
    (first x k : ℤ) = pf x k k :=
  have hp : 0 ≤ pf x k k := by
    simp only [pf,Matrix.mul_apply,transpose_apply]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have he := pf_eq hx k k
  by
    rw [first,Nat.sub_eq]
    omega

theorem cross_eq (hx : valid x = true) :
    (cross x : ℤ) = |pf x 0 1| := by
  rw [cross, Fast.mag_cast, ← pf_eq hx 0 1]
  rfl

def realFactors {n : ℕ} (A : Matrix Label (Fin n) ℤ) : Factors n :=
  Matrix.of fun i j => (A i j : ℝ) / 4096

def Z (x : ℕ) : Table :=
  realFactors (P x) * (realFactors (P x))ᵀ - realFactors (N x) * (realFactors (N x))ᵀ

theorem factor_lift {n : ℕ} (A : Matrix Label (Fin n) ℤ) :
    realFactors A * (realFactors A)ᵀ = unit • lift (A*Aᵀ) := by
  ext i j
  simp only [realFactors,Matrix.mul_apply, Matrix.of_apply,Matrix.transpose_apply, unit,lift,
    Matrix.map_apply, Int.coe_castRingHom,Int.cast_sum,Int.cast_mul,Matrix.smul_apply,
    smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Z_eq (x : ℕ) : Z x = unit • lift (slopes x) := by
  rw [Z, factor_lift, factor_lift, slopes, lift_sub,smul_sub]

theorem z_digit (x : ℕ) (i j : Label) : Z x i j = unit * slopes x i j := by
  rw [Z_eq,Matrix.smul_apply]
  rfl

theorem small_gram (x : ℕ) (i j : Fin 2) :
    ((realFactors (P x))ᵀ * realFactors (P x)) i j = unit * pf x i j := by
  simp only [realFactors,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,pf,
      Int.cast_sum,Int.cast_mul,mul_sum,unit]
  exact sum_congr rfl fun _ _ => by ring

end T22.Rank.Direct

