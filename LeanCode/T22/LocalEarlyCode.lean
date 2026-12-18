import T22.LocalEarlyAngle
import T22.ForceCrossRadial

/-! Three degree-bounded tensor programs. Input coordinates are already
normalized to [-1,1]. Inner sums use the least significant axis. -/
noncomputable section
namespace T22.EarlyAngle
open CAP.Wsos Finset
open ForceCross (R cheb cheb_val)

def adjacent (c : ℕ → ℤ) (i : ℕ) :=
  2*c i - (if i=0 then 0 else c (i-1)) - (if i=1 then c 0 else 0) -
    (if i<16 then c (i+1) else 0)

def weighted : Coeff := fun i j k => 70011 * adjacent (fun a => turn a j k) i

def corrected (x y z : ℝ) :=
  eval 17 weighted (Moment.Theta.weak x) (Moment.Theta.rim y) (Moment.Theta.rim z) /
    (2^53*140000)

def part (c : ℤ) (x : R) : R :=
  if c = 0 then R.nat 0 else if c < 0 then -(R.nat c.natAbs * x) else R.nat c.natAbs * x

theorem part_val (c : ℤ) (X : R) (x y z : ℝ) :
    (part c X).val x y z = c * X.val x y z := by
  have ha : (c.natAbs : ℝ) = |(c:ℝ)| := by simp
  unfold part
  split_ifs with h0 hn
  · simp [h0]
  · simp only [R.val_neg,R.val_mul,R.val_nat,ha,abs_of_neg
      (show (c:ℝ) < 0 by exact_mod_cast hn),neg_mul,neg_neg]
  · simp only [R.val_mul,R.val_nat,ha,abs_of_nonneg
      (show (0:ℝ) ≤ c by exact_mod_cast le_of_not_gt hn)]

def program (n : ℕ) (c : Coeff) (X Y Z : R) : R :=
  R.sum (fun k => R.sum (fun j =>
    R.sum (fun i => part (c i j k) (cheb X i)) n * cheb Y j) n * cheb Z k) n

theorem program_val (n : ℕ) (c : Coeff) (X Y Z : R) (x y z : ℝ) :
    (program n c X Y Z).val x y z =
      eval n c (X.val x y z) (Y.val x y z) (Z.val x y z) := by
  simp only [program,eval,R.val_sum,R.val_mul,part_val,cheb_val,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def strongR (X Y Z : R) := R.divide (program 11 strong X Y Z) (2^52)
def weakR (X Y Z : R) := R.divide (program 17 weak X Y Z) (2^52)
def weightedR (X Y Z : R) := R.divide (program 17 weighted X Y Z) (2^53*140000)

theorem strongR_val (X Y Z : R) (x y z : ℝ) :
    (strongR X Y Z).val x y z =
      eval 11 strong (X.val x y z) (Y.val x y z) (Z.val x y z) / 2^52 := by
  simp only [strongR,R.val_div _ _ (show 0 < (2^52:ℕ) by decide),program_val,
    Nat.cast_pow,Nat.cast_ofNat]

theorem weakR_val (X Y Z : R) (x y z : ℝ) :
    (weakR X Y Z).val x y z =
      eval 17 weak (X.val x y z) (Y.val x y z) (Z.val x y z) / 2^52 := by
  simp only [weakR,R.val_div _ _ (show 0 < (2^52:ℕ) by decide),program_val,
    Nat.cast_pow,Nat.cast_ofNat]

theorem weightedR_val (X Y Z : R) (x y z : ℝ) :
    (weightedR X Y Z).val x y z =
      eval 17 weighted (X.val x y z) (Y.val x y z) (Z.val x y z) / (2^53*140000) := by
  simp only [weightedR,R.val_div _ _ (show 0 < (2^53*140000:ℕ) by decide),program_val,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

end T22.EarlyAngle
