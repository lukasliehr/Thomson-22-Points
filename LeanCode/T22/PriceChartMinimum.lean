import T22.PriceChartTensor
import CAP.Core.PackedLemmas

/-! Simultaneous minimum on unsigned 63-bit inputs. A 64-bit slot
provides one guard bit for subtracting the candidate values. -/
noncomputable section
namespace T22.Price.Chart.Batch
open Finset CAP

def hi (n : ℕ) := 2^63 * ones 64 n
def whole (n : ℕ) := (2^64-1) * ones 64 n
def choice (n x y : ℕ) := Nat.mul (2^64-1)
  (Nat.shiftRight (Nat.land (Nat.sub (Nat.add (hi n) y) x) (hi n)) 63)
def lesser (n x y : ℕ) :=
  frcN (choice n x y) fun mask =>
    Nat.add (Nat.land x mask) (Nat.land y (Nat.sub (whole n) mask))

def wins (x y : ℕ) : ℕ := if x ≤ y then 1 else 0

theorem high (n : ℕ) : hi n = packSum 64 n (fun _ => 2^63) := by
  rw [hi,ones_eq _ _ (by decide),← packSum_const]

theorem all (n : ℕ) : whole n = packSum 64 n (fun _ => 2^64-1) := by
  rw [whole,ones_eq _ _ (by decide),← packSum_const]

theorem diff {x y : ℕ} (hx : x < 2^63) (hy : y < 2^63) :
    (2^63+y-x) &&& 2^63 = 2^63 * wins x y := by
  have e := and_hi 64 63 (2^63+y-x) (by decide) (by omega)
  rw [show (2:ℕ)^64-2^63=2^63 from by decide] at e
  rw [e,wins]
  split <;> congr 1 <;> omega

def Small (n : ℕ) (f : ℕ → ℕ) := ∀ j < n, f j < 2^63

variable {n : ℕ} {f g : ℕ → ℕ}

theorem decision (hf : Small n f) (hg : Small n g) :
    choice n (packSum 64 n f) (packSum 64 n g) =
      packSum 64 n (fun i => (2^64-1)*wins (f i) (g i)) := by
  have he (i : ℕ) (hl : i < n) : f i ≤ 2^63 + g i := (hf _ hl).le.trans (Nat.le_add_right _ _)
  have ht (i : ℕ) (hl : i < n) : 2^63+g i-f i < 2^64 := by have := hg i hl; omega
  have hs : packSum 64 n (fun i => (2^63+g i-f i) &&& 2^63) =
      2^63 * packSum 64 n (fun i => wins (f i) (g i)) :=
    (packSum_congr _ _ (fun i hl => diff (hf i hl) (hg i hl))).trans (packSum_mul _ _ _ _)
  simp only [choice,Nat.add_eq,Nat.sub_eq,Nat.land_eq,Nat.mul_eq,Nat.shiftRight_eq,high]
  rw [← packSum_add,packSum_sub _ _ _ _ he,
    packSum_and _ _ _ _ ht (fun _ _ => by decide), hs,
    Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by decide),packSum_mul]

theorem filled {x : ℕ} (h : x < 2^63) : x &&& (2^64 - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem minimum (hf : Small n f) (hg : Small n g) :
    lesser n (packSum 64 n f) (packSum 64 n g) = packSum 64 n (fun i => min (f i) (g i)) := by
  let m (i) := (2^64-1)*wins (f i) (g i)
  have hb (i : ℕ) (_ : i < n) : m i ≤ 2^64-1 := by unfold m wins; split <;> simp
  have hc (i : ℕ) (h : i < n) : m i < 2^64 := Nat.lt_succ_iff.mpr (hb i h)
  have hd (i : ℕ) (_ : i < n) : 2^64-1 - m i < 2^64 := by omega
  have hw {s : ℕ → ℕ} (h : Small n s) (i : ℕ) (hi : i < n) : s i < 2^64 :=
    (h i hi).trans (by decide)
  simp only [lesser,frcN,decision hf hg,Nat.land_eq,Nat.add_eq,Nat.sub_eq,all]
  rw [packSum_and _ _ _ _ (hw hf) hc,packSum_sub _ _ _ _ hb,packSum_and _ _ _ _ (hw hg) hd,
    ← packSum_add]
  apply packSum_congr
  intro i hi
  by_cases e : f i ≤ g i
  · simp [m,wins,e]; exact filled (hf i hi)
  · simp [m,wins,e,min_eq_right (le_of_not_ge e)]; exact filled (hg i hi)

end T22.Price.Chart.Batch
