import T22.DirectDigits
import T22.RankWitness

/-!
# Sign reversal on the last nineteen slots
For rows u and v, u times the signed v yields the difference of the
two Gram matrices, with the first two columns supplying the positive part.
-/
noncomputable section
namespace T22.Rank.Direct
open CAP CAP.PSD Finset Fast Matrix
open scoped Matrix

def changed (x i : ℕ) := if i < 2 then slot w x i else 2*c - slot w x i

variable {x : ℕ}

set_option exponentiation.threshold 1024 in
theorem flip_eq (hx : Good 21 x) : flip x = packSum w 21 (changed x) := by
  have hl := packSum_mod w 2 21 (slot w x) (by decide) (fun j _ => slot_lt w x j)
  have hu := packSum_div w 2 21 (slot w x) (by decide) (fun j _ => slot_lt w x j)
  rw [packSum_slot _ _ _ hx.1] at hl hu
  have he : 16384 * ones w 19 = packSum w 19 (fun _ => 2*c) := by
    rw [ones_eq _ _ (by decide), packSum_const _ _ (2*c)]
    rfl
  change (x &&& mask 72) + ((16384 * ones w 19 - (x >>> 72)) <<< 72) = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show 72 = w*2 by decide, hl, hu, he,
    packSum_sub w 19 (fun _ => 2*c) (fun j => slot w x (j+2)) (fun j hj => hx.2 _ (by omega)),
    packSum_split w 2 21 (changed x) (by decide)]
  have h1 := packSum_congr w 2 (f := slot w x) (g := changed x)
    (fun j hj => (if_pos hj).symm)
  rw [h1, mul_comm _ (2 ^ (w*2))]
  simp only [show ∀ j, changed x (j+2) = 2*c - slot w x (j+2)
    from fun j => if_neg (by omega)]

theorem flip_bound (hx : Good 21 x) (i : ℕ) (hi : i < 21) : changed x i ≤ 2*c :=
  if h : i < 2 then by simpa only [changed,if_pos h] using hx.2 i hi
  else by simp only [changed, if_neg h]; exact Nat.sub_le _ _

theorem flip_digit (hx : Good 21 x) {i : ℕ} (hi : i < 21) :
    slot w (flip x) i = changed x i := by
  rw [flip_eq hx,slot_packSum _ _ _ (fun j hj => (flip_bound hx j hj).trans_lt (by decide)) _ hi]

theorem good_flip (hx : Good 21 x) : Good 21 (flip x) :=
  ⟨(flip_eq hx).trans_lt (packSum_lt w _ _ (fun j hj => (flip_bound hx j hj).trans_lt (by decide))),
   fun i hi => (flip_digit hx hi).trans_le (flip_bound hx i hi)⟩

theorem components (hx : Good 21 x) {i : ℕ} (hi : i < 21) :
    comp (flip x) i = if i < 2 then comp x i else -comp x i := by
  rw [comp,flip_digit hx hi,changed,comp]
  split
  · rfl
  · rw [Nat.cast_sub (hx.2 _ hi),Nat.cast_mul,Nat.cast_ofNat]; ring

def P (x : ℕ) : Matrix Label (Fin 2) ℤ := Matrix.of fun i j => comp (u x i) j
def N (x : ℕ) : Matrix Label (Fin 19) ℤ := Matrix.of fun i j => comp (u x i) (2+j.val)
def slopes (x : ℕ) : Raw := P x * (P x)ᵀ - N x * (N x)ᵀ

theorem slopes_eq (hx : valid x = true) (i j : Label) :
    (value x i j : ℤ) - Bin.biasZ = slopes x i j := by
  have hy := row_ok hx j.isLt
  rw [value, code_eq (row_ok hx i.isLt) (good_flip hy) (by decide) (by decide),
      product, show 21 = 2+19 by decide, sum_range_add]
  have low (k : ℕ) (hk : k ∈ range 2) : comp (flip (u x j)) k = comp (u x j) k :=
    (components hy ((mem_range.mp hk).trans (by decide))).trans (if_pos (mem_range.mp hk))
  have high (k : ℕ) (hk : k ∈ range 19) : comp (flip (u x j)) (2+k) = -comp (u x j) (2+k) :=
    (components hy (by have := mem_range.mp hk; omega)).trans (if_neg (by omega))
  rw [sum_congr rfl (fun k hk => congrArg (comp (u x i) k * ·) (low k hk)),
      sum_congr rfl (fun k hk => congrArg (comp (u x i) (2+k) * ·) (high k hk))]
  simp only [slopes, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, P, N,
    Matrix.of_apply, mul_neg, sum_neg_distrib, sub_eq_add_neg]
  rw [Fin.sum_univ_eq_sum_range (fun k => comp (u x i) k * comp (u x j) k),
      Fin.sum_univ_eq_sum_range (fun k => comp (u x i) (2+k) * comp (u x j) (2+k))]

def column (x k : ℕ) (i : ℕ) := slot w (u x i) k

theorem colWord_eq (x k : ℕ) :
    colWord x k = packSum w 22 (column x k) := by
  rw [colWord, addUp_eq, Fin.sum_univ_eq_sum_range (fun i => Nat.shiftLeft (slot w (u x i) k) (Nat.mul w i))]
  simp only [column,packSum,show ∀ x k, Nat.shiftLeft x k = x * 2^k from Nat.shiftLeft_eq,Nat.mul_eq]

theorem col_good (hx : valid x = true) {k : ℕ} (hk : k < 21) :
    Good 22 (colWord x k) :=
  have hc (i) (hi : i < 22) : column x k i ≤ 2*c := (row_ok hx hi).2 k hk
  have ht (i) (hi : i < 22) : column x k i < 2^w := (hc i hi).trans_lt (by decide)
  ⟨(colWord_eq x k).trans_lt (packSum_lt _ _ _ ht), fun i hi =>
    by rw [colWord_eq,slot_packSum _ _ _ ht _ hi]; exact hc _ hi⟩

end T22.Rank.Direct

