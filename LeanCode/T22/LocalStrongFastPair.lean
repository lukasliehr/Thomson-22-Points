import Mathlib.Algebra.BigOperators.Fin
import T22.LocalStrongFast
import T22.LocalStrongPackedRatio
import Mathlib.Data.Fin.VecNotation

/-! The signed weights and row budgets of the degree-seven natural-number checker. -/
namespace T22.Packed.Fast

open Finset CAP

noncomputable section

theorem force {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl
theorem s7_eq (a b c d e f g : ℕ) : s7 a b c d e f g = a+b+(c+d)+(e+f+g) := rfl

abbrev Key := Option (Fin 7)

def weight (a b c d e f g : ℕ) : Key → ℤ
  | none => 2^30
  | some k => (![a,b,c,d,e,f,g] k : ℤ) - 34359738368

def lookup : Key → ℕ
  | none => 0
  | some i => i.val + 1

def signed (m : ℕ) (cols : ℕ → ℕ) (k : Key) : ℤ :=
  (cols (lookup k) : ℤ) - 2^28 * (ones 64 (m*16) : ℤ)

def fieldSum (m : ℕ) (cols : ℕ → ℕ) (w : Key → ℤ) : ℤ :=
  2^62 * (ones 64 (m*16) : ℤ) + ∑ k, w k * signed m cols k

theorem weight_at (a b c d e f g : ℕ) :
    weight a b c d e f g none = 2^30 ∧
    weight a b c d e f g (some 0) = (a:ℤ)-34359738368 ∧
    weight a b c d e f g (some 1) = (b:ℤ)-34359738368 ∧
    weight a b c d e f g (some 2) = (c:ℤ)-34359738368 ∧
    weight a b c d e f g (some 3) = (d:ℤ)-34359738368 ∧
    weight a b c d e f g (some 4) = (e:ℤ)-34359738368 ∧
    weight a b c d e f g (some 5) = (f:ℤ)-34359738368 ∧
    weight a b c d e f g (some 6) = (g:ℤ)-34359738368 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sum_weights (f : Key → ℤ) :
    ∑ k, f k = f none + (f (some 0) + (f (some 1) + (f (some 2) +
      (f (some 3) + (f (some 4) + (f (some 5) + f (some 6))))))) := by
  rw [Fintype.sum_option]
  simp [Fin.sum_univ_succ]

theorem abs_nat (x : ℕ) :
    |(x:ℤ)-34359738368| = (x:ℤ) + 2*(↑(34359738368 - x : ℕ) : ℤ) - 34359738368 := by
  rw [abs_eq_max_neg]
  omega

theorem neg_nat (x : ℕ) :
    min 0 ((x:ℤ)-34359738368) = -(↑(34359738368 - x : ℕ) : ℤ) := by omega

theorem loss_eq (a b c d e f g : ℕ) :
    Packed.loss (weight a b c d e f g) = -(negatives a b c d e f g : ℤ) := by
  simp only [Packed.loss, sum_weights, weight_at a b c d e f g, negatives, s7_eq, Nat.cast_add, neg_nat, Nat.sub_eq]
  omega

theorem budget {a b c d e f g : ℕ}
    (h : (s7 a b c d e f g) + 2*(negatives a b c d e f g) < 256624295936) :
    ∑ k, |weight a b c d e f g k| < 2^34 ∧ negatives a b c d e f g ≤ 2^34 := by
  simp only [s7_eq, negatives, Nat.sub_eq, sum_weights, weight_at a b c d e f g, abs_nat,
    abs_of_nonneg (show (0:ℤ) ≤ 2^30 by decide)] at h ⊢
  omega

theorem sub_cast {a b : ℕ} {z : ℤ} (hz : 0 ≤ z) (he : (a:ℤ) - b = z) :
    ((Nat.sub a b : ℕ) : ℤ) = z :=
  (Nat.cast_sub (by omega : b ≤ a)).trans he

theorem mul_cast (a b : ℕ) : ((Nat.mul a b : ℕ) : ℤ) = (a:ℤ)*b := Nat.cast_mul ..
theorem add_cast (a b : ℕ) : ((Nat.add a b : ℕ) : ℤ) = (a:ℤ)+b := Nat.cast_add ..

theorem combine_eq (m : ℕ) (cols : ℕ → ℕ) (a b c d e f g : ℕ)
    (hp : 0 ≤ fieldSum m cols (weight a b c d e f g)) :
    (combine m cols a b c d e f g : ℤ) = fieldSum m cols (weight a b c d e f g) := by
  apply sub_cast hp
  simp only [s7_eq, Nat.mul_eq, Nat.add_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, fieldSum,
    sum_weights, weight_at a b c d e f g, signed, lookup,
    show (0:Fin 7).val + 1 = 1 by rfl, show (1:Fin 7).val + 1 = 2 by rfl,
    show (2:Fin 7).val + 1 = 3 by rfl, show (3:Fin 7).val + 1 = 4 by rfl,
    show (4:Fin 7).val + 1 = 5 by rfl,
    show (5:Fin 7).val + 1 = 6 by rfl, show (6:Fin 7).val + 1 = 7 by rfl]
  ring

end
end T22.Packed.Fast

