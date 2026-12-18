import T22.MomentCheb
import CAP.Core.PackedLemmas

/-! A linear recurrence for the Chebyshev powers in the moment prices.
At index zero both steps go to one. The three shifted vectors below
are the two directions and the extra term for this boundary. -/
noncomputable section
namespace T22.Moment.Transform
open CAP Finset

abbrev Weights := ℕ → ℕ
abbrev Values := ℕ → ℝ

def push (f : Weights) : Weights
  | 0 => 0
  | j+1 => f j

def drop (f : Weights) : Weights := fun j => f (j+1)

def bounce (f : Weights) : Weights := fun i => if i = 1 then f 0 else 0

def act (n : ℕ) (f : Weights) : Weights :=
  fun i => push f i + (if i < n then drop f i else 0) + bounce f i

def walk : ℕ → Weights
  | 0 => fun i => if i = 0 then 1 else 0
  | n+1 => act n (walk n)

def ev (m : ℕ) (f : Weights) (v : Values) : ℝ :=
  ∑ i ∈ range m, (f i:ℝ) * v i

theorem ev_add (m : ℕ) (f g : Weights) (v : Values) :
    ev m (fun i => f i + g i) v = ev m f v + ev m g v := by
  simp only [ev,Nat.cast_add,add_mul,sum_add_distrib]

theorem ev_mul (m c : ℕ) (f : Weights) (v : Values) :
    ev m (fun i => c * f i) v = c * ev m f v := by
  simp only [ev,Nat.cast_mul,mul_sum,mul_assoc]

theorem ev_push (n : ℕ) (f : Weights) (v : Values) :
    ev (n+2) (push f) v = ev (n+1) f (fun i => v (i+1)) := by
  simp [ev,sum_range_succ' _ (n+1),push]

theorem ev_bounce (n : ℕ) (f : Weights) (v : Values) :
    ev (n+2) (bounce f) v = f 0 * v 1 := by
  simp [ev,bounce,ite_mul]

theorem ev_drop (n : ℕ) (f : Weights) (v : Values) :
    ev (n+2) (fun i => if i < n then drop f i else 0) v =
      ev n (drop f) v := by
  simp only [ev,sum_range_succ,lt_self_iff_false,Nat.not_succ_lt_self,if_false,Nat.cast_zero,
    zero_mul,add_zero]
  exact sum_congr rfl fun i h => by rw [if_pos (mem_range.mp h)]

def forward (v : Values) (i : ℕ) := (v (i+1) + v (down i))/2

theorem ev_act (n : ℕ) (f : Weights) (v : Values) :
    ev (n+2) (act n f) v = 2 * ev (n+1) f (forward v) :=
  have h₁ : ev n (drop f) v + f 0 * v 1 = ev (n+1) f (fun i => v (down i)) :=
    by simp only [ev, sum_range_succ',drop,down]
  have h₂ (i : ℕ) : (f i:ℝ) * v (i+1) + (f i:ℝ)*v (down i) =
      2 * ((f i:ℝ) * forward v i) := by unfold forward; ring
  calc
    _ = ev (n+1) f (fun i => v (i+1)) + ev (n+1) f (fun i => v (down i)) := by
      unfold act
      rw [ev_add,ev_add,ev_push,ev_drop,ev_bounce,add_assoc,h₁]
    _ = _ := by simp only [ev,← sum_add_distrib,mul_sum,h₂]

theorem lift_forward (v : Values) :
    ∀ n j, lift (forward v) n j = lift v (n+1) j
  | 0,_ => rfl
  | n+1,j =>
    congrArg (· / 2) (congrArg₂ (· + ·) (lift_forward v n (j+1)) (lift_forward v n (down j)))

theorem ev_walk : ∀ n (v : Values), ev (n+1) (walk n) v = 2^n * lift v n 0
  | 0,v => by simp [ev,walk,lift]
  | n+1,v =>
    calc
      _ = 2 * ev (n+1) (walk n) (forward v) := ev_act _ _ _
      _ = _ := by rw [ev_walk n, lift_forward, pow_succ', mul_assoc]

theorem ones_lift : ∀ n j, lift (fun _ => 1) n j = 1
  | 0,_ => rfl
  | n+1,j => by rw [lift,ones_lift n (j+1),ones_lift n (down j)]; norm_num

theorem walk_sum (n : ℕ) : ∑ i ∈ range (n+1), walk n i = 2^n :=
  have h : ((∑ i ∈ range (n+1), walk n i : ℕ) : ℝ) = ((2^n:ℕ):ℝ) :=
    by simpa only [ev,ones_lift,mul_one,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] using!
      ev_walk n (fun _ => 1)
  Nat.cast_injective (R := ℝ) h

theorem walk_le (n i : ℕ) (hi : i < n+1) : walk n i ≤ 2^n :=
  (single_le_sum (f := walk n) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_eq (walk_sum n)

theorem high_zero (f : Weights) (n : ℕ) (w : ℕ) :
    packSum w (n+1) (fun i => if i < n then f i else 0) = packSum w n f := by
  simp only [packSum,sum_range_succ,lt_self_iff_false,if_false,zero_mul,add_zero]
  exact sum_congr rfl fun i h => by rw [if_pos (mem_range.mp h)]

theorem high_zero_two (f : Weights) (n w : ℕ) :
    packSum w (n+2) (fun i => if i < n then f i else 0) = packSum w n f := by
  rw [show packSum w (n+2) (fun i => if i < n then f i else 0) =
      packSum w (n+1) (fun i => if i < n then f i else 0)
      by simp [packSum,sum_range_succ],high_zero]

def packed (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let x := packed w n
    Nat.add (Nat.add (Nat.shiftLeft x w) (Nat.shiftRight x w))
      (Nat.shiftLeft (Nat.land x (mask w)) w)

theorem pack_push (w n : ℕ) (f : Weights) :
    packSum w (n+2) (push f) = packSum w (n+1) f <<< w :=
  by simp only [packSum_succ w (n+1), push,zero_add,Nat.shiftLeft_eq,mul_comm]

theorem pack_bounce (w n : ℕ) (f : Weights) :
    packSum w (n+2) (bounce f) = f 0 <<< w := by
  simp [packSum,bounce,ite_mul,Nat.shiftLeft_eq]

theorem packed_eq (w : ℕ) : ∀ n, n < w → packed w n = packSum w (n+1) (walk n)
  | 0,_ => by simp [packed,packSum,walk]
  | n+1,h =>
    have h0 : walk n 0 < 2^w :=
      (walk_le n 0 (Nat.succ_pos _)).trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_succ_lt h))
    have e := packed_eq w n (Nat.lt_of_succ_lt h)
    by
      rw [packed,walk,e]
      unfold act
      rw [packSum_add,packSum_add,pack_push,pack_bounce,high_zero_two]
      exact congrArg₂ (· + ·)
        (congrArg (_ + ·)
          ((Nat.shiftRight_eq_div_pow _ _).trans (packSum_succ_div w n (walk n) h0)))
        (congrArg (· <<< w)
          ((show packSum w (n+1) (walk n) &&& mask w = packSum w (n+1) (walk n) % 2^w from
            by rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod]).trans (packSum_succ_mod w n _ h0)))

end T22.Moment.Transform
