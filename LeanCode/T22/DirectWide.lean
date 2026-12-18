import T22.DirectMask

/-! Gather a graph6 neighborhood by one multiplication.
The 480-bit fields isolate independent copies of the graph word.
A reduction modulo 2^472 - 1 converts them to eight-bit lanes. -/
noncomputable section
namespace T22.Rank.Direct.Wide
open Fast CAP CAP.PSD Labels CAP.Enum Finset

def pos (i j : ℕ) := Nat.sub 233 (Nat.add i (Nat.div (Nat.mul j (Nat.sub j 1)) 2))
def digit (i j : ℕ) :=
  Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ) 0 (Nat.shiftLeft 1 (Nat.sub 234 (pos j i))) (Nat.blt j i))
    (Nat.shiftLeft 1 (Nat.sub 234 (pos i j))) (Nat.blt i j)
def multiplier (i : ℕ) := addUp (fun j => Nat.shiftLeft (digit i j) (Nat.mul 480 j)) 22
def neigh (g i : ℕ) :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.mul g (multiplier i)) 234)
       (ones 480 22)) (Nat.sub (Nat.shiftLeft 1 472) 1)

def classify (g i j : ℕ) :=
  let a := count (neigh g i)
  let b := count (neigh g j)
  key (Nat.land 1 (Nat.shiftRight g (pos i j))) (min a b-4) (max a b-4)
    (count (Nat.land (neigh g i) (neigh g j)))

theorem reduce (m : ℕ) (f : ℕ → ℕ) :
    packSum 480 m f ≡ packSum 8 m f [MOD 2^472-1] := by
  have h : (2:ℕ)^480 ≡ 2^8 [MOD 2^472-1] := by decide +kernel
  unfold packSum
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,pow_mul,pow_mul]
    exact ih.add ((h.pow m).mul_left _)

theorem isolate (x : ℕ) : x &&& 2^234 = 2^234 * (1 &&& (x / 2^234)) := by
  rw [← Nat.mod_add_div (x &&& 2^234) (2^234), Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp [Nat.and_comm]

theorem pick (g p : ℕ) (hp : p ≤ 234) :
    (g*(1 <<< (234 - p))) &&& 2^234 = 2^234 * (1 &&& (g >>> p)) := by
  rw [isolate,Nat.shiftRight_eq_div_pow,Nat.one_shiftLeft]
  have hd : g * 2^(234-p) / 2^234 = g / 2^p := by
    have he : (2:ℕ)^234 = 2^p * 2^(234-p) := (congrArg ((2:ℕ)^·)
       (Nat.add_sub_of_le hp).symm).trans (pow_add _ _ _)
    conv_lhs => rhs; rw [he]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  rw [hd]

theorem upper_eq (g i j : ℕ) :
    (Labels.upper g i j).toNat = 1 &&& (g >>> pos i j) := by
  change (Nat.beq (1 &&& (g >>> pos i j)) 1).toNat = _
  rw [Nat.and_comm,Nat.and_one_is_mod]
  have h := Nat.mod_lt (g >>> pos i j) (by decide : 0 < 2)
  rcases (show (g >>> pos i j) % 2 = 0 ∨ (g >>> pos i j) % 2 = 1 by omega) with e|e <;>
    rw [e] <;> rfl

theorem digit_eq (g : ℕ) (i : Label) {j : ℕ} (hj : j < 22) :
    g * digit i j &&& 2^234 = 2^234 * bits g i j := by
  have hp (a b : ℕ) : pos a b ≤ 234 := le_trans (Nat.sub_le _ _) (by decide)
  unfold bits edge vertex digit
  simp only [Nat.mod_eq_of_lt hj]
  cases h : Nat.blt i.val j
  · cases e : Nat.blt j i.val
    · simp
    · simp only [Bool.true_and, Bool.false_eq_true, if_false, upper_eq]
      exact pick _ _ (hp _ _)
  · simp only [if_true,upper_eq]
    exact pick _ _ (hp _ _)

theorem digit_le (i j : ℕ) : digit i j ≤ 2^234 := by
  have h (p : ℕ) : (1 <<< (234-p)) ≤ 2^234 := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  unfold digit
  cases Nat.blt i j
  · cases Nat.blt j i
    · exact Nat.zero_le _
    · exact h _
  · exact h _

end T22.Rank.Direct.Wide
