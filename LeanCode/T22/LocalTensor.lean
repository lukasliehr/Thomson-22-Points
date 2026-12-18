import T22.LocalMatrix

/-! Control a symmetric cubic by the Frobenius Gram matrix of its slices.
The positive row weights amount to one final diagonal congruence. -/
noncomputable section
namespace T22.Local
open Matrix Finset
open scoped Matrix

variable {n : ℕ}

def weighted (D : Mat n) (w : Vec n) : Mat n :=
  Matrix.of fun i j => w i * ((if i = j then 34^2 else 0) - D i j) * w j

private theorem row_to_diag (D : Mat n) (w : Vec n)
    (hs : ∀ i j, D i j = D j i) (hw : ∀ i, 0 < w i)
    (hr : ∀ i, (∑ j, |D i j| * w j) < 34^2 * w i) :
    Rows (weighted D w) :=
  have hs' : ∀ i j, weighted D w i j = weighted D w j i := fun i j => by
    simp only [weighted, Matrix.of_apply, hs i j, eq_comm (a := i) (b := j)]
    ring
  have he : ∀ i j, (if j = i then 0 else |weighted D w i j|) =
      w i * (|D i j| * w j) - (if j = i then w i * (|D i i| * w i) else 0) :=
    fun i j => if h : j = i then by simp [h]
      else by simp [weighted, h, Ne.symm h, abs_mul, abs_of_pos (hw i), abs_of_pos (hw j), mul_assoc]
  ⟨hs', fun i =>
    have h₁ : (∑ j, if j = i then 0 else |weighted D w i j|) =
        w i * (∑ j, |D i j| * w j) - w i * (|D i i| * w i) := by
      simp only [he, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]
    have h₂ := mul_lt_mul_of_pos_left (hr i) (hw i)
    have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (D i i)) (sq_nonneg (w i))
    have h₄ : weighted D w i i = w i * (34^2-D i i) * w i := by simp [weighted]
    by linarith only [h₁,h₂,h₃,h₄]⟩

private theorem weighted_bound {D : Mat n} {w : Vec n} (hw : ∀ i, 0 < w i)
    (hr : Rows (weighted D w)) (x : Vec n) :
    form D x ≤ 34^2 * square x :=
  let v := fun i => x i / w i
  have hv : ∀ i, v i * w i = x i := fun i => div_mul_cancel₀ _ (hw i).ne'
  have he : ∀ i j, v i * weighted D w i j * v j =
      (if i = j then 34^2*x i^2 else 0) - x i * D i j * x j := fun i j => calc
    _ = v i*w i * ((if i = j then 34^2 else 0) - D i j) * (v j*w j) := by
      simp only [weighted, Matrix.of_apply]
      ring
    _ = _ := if h : i = j then by rw [h, hv]; simp; ring
      else by rw [hv, hv, if_neg h, if_neg h]; ring
  have hform : form (weighted D w) v = 34^2 * square x - form D x := by
    simp only [form, square, he, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum]
  sub_nonneg.mp ((hr.nonneg v).trans_eq hform)

def sliceGram (C : Fin n → Mat n) : Mat n :=
  Matrix.of fun i j => ∑ k, ∑ l, C i k l * C j k l

def combine (C : Fin n → Mat n) (x : Vec n) : Mat n :=
  Matrix.of fun k l => ∑ i, x i * C i k l

private theorem combine_square (C : Fin n → Mat n) (x : Vec n) :
    (∑ k, ∑ l, combine C x k l ^ 2) = form (sliceGram C) x :=
  have e : ∀ k l, combine C x k l ^ 2 = ∑ i, ∑ j, x i * (C i k l * C j k l) * x j :=
    fun k l => calc
      _ = ∑ i, ∑ j, (x i * C i k l) * (x j * C j k l) :=
        (sq _).trans (sum_mul_sum _ _ _ _)
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  by
    simp only [e, form, sliceGram, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, k]; rw [sum_comm]
    exact sum_comm.trans (sum_congr rfl fun i _ =>
      (sum_congr rfl fun k _ => sum_comm).trans sum_comm)

private theorem frobenius (M : Mat n) (z : Vec n) :
    (form M z)^2 ≤ (∑ k, ∑ l, M k l ^ 2) * (square z)^2 :=
  have h := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun p : Fin n × Fin n => M p.1 p.2)
    (fun p => z p.1 * z p.2)
  have e1 : (∑ i, ∑ j, M i j * (z i * z j)) = form M z :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : (∑ i : Fin n, ∑ j : Fin n, (z i * z j)^2) = (square z)^2 := by
    rw [square, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  by simpa only [sum_product, e1, e2] using h

def RowBound (C : Fin n → Mat n) (w : Vec n) : Prop :=
  ∀ i, (∑ j, |sliceGram C i j| * w j) < 34^2 * w i

theorem cubic_control (C : Fin n → Mat n) {w : Vec n} (hw : ∀ i, 0 < w i)
    (hr : RowBound C w) (x z : Vec n) (hx : square x ≤ (29/1000)^2) :
    |form (combine C x) z| ≤ 34*(29/1000)*square z :=
  have hs : ∀ i j, sliceGram C i j = sliceGram C j i := fun i j =>
    by simp only [sliceGram, Matrix.of_apply, mul_comm (C i _ _) (C j _ _)]
  have hm := weighted_bound hw (row_to_diag _ _ hs hw hr) x
  have hb : (∑ k, ∑ l, combine C x k l ^ 2) ≤ 34^2 * (29/1000)^2 :=
    (combine_square C x).trans_le (hm.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _)))
  have hsq := (frobenius (combine C x) z).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  abs_le_of_sq_le_sq (by simpa only [mul_pow] using hsq)
    (mul_nonneg (by norm_num) (square_nonneg z))

end T22.Local
