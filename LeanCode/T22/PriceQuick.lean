import T22.PriceCheck
import T22.DirectGather

/-! The inner loop for a packed 512-row comparison. All hot operations
use natural numbers. Convert the signs only once per Gram coefficient. -/
noncomputable section
namespace T22.Price.Quick
set_option maxRecDepth 12000
open CAP CAP.Enum Rank Rank.Labels Replay
open Lanes (Order Box add)

abbrev Weights := Order → ℕ

def bias : ℕ := 34359738368
def signed (x : ℕ) : ℤ := (x:ℤ)-34359738368

def mag (x : ℕ) := Nat.add (Nat.sub x bias) (Nat.sub bias x)
def column (x w : ℕ) :=
  if Nat.blt x bias then Nat.sub (Nat.mul 536870911 (ones 64 512)) w else w

def size (z : Weights) := Nat.add 1073741824 (add (fun k => mag (z k)))
def cost (z : Weights) (b : Box) (s : ℕ) :=
  Nat.add (Nat.mul s (ones 64 512))
    (Nat.add (Nat.mul 1073741824 b.q) (add fun i => Nat.mul (mag (z i)) (column (z i) (b.p i))))

def high : ℕ := Nat.mul 9223372036854775808 (ones 64 512)
def accepts (z : Weights) (b : Box) (P N : ℕ) :=
  frcN (size z) fun u =>
    frcN (Nat.add N (Nat.mul u 268435456)) fun n =>
      let k := Nat.sub P n
      Nat.ble n P && Nat.blt (Nat.add k (Nat.mul u 536870912)) (Nat.shiftLeft 1 64) &&
      Nat.beq (Nat.land (cost z b k) high) high

theorem mag_eq (x : ℕ) : mag x = (signed x).natAbs := by
  simp only [mag,signed,Nat.add_eq,Nat.sub_eq,bias]
  omega

theorem column_eq (x w : ℕ) : column x w = Lanes.flip (signed x) w :=
  have e : Nat.blt x bias = true ↔ signed x < 0 := by
    simp only [Nat.blt_eq,bias,signed]
    omega
  by rw [column,Lanes.flip,if_congr e rfl rfl]; rfl

theorem size_eq (z : Weights) : size z = Lanes.mass (signed ∘ z) :=
  by simp only [size,Lanes.mass,mag_eq,Function.comp_apply]; rfl

theorem cost_eq (z : Weights) (b : Box) (x : ℤ) :
    cost z b (Lanes.off (signed ∘ z) x).toNat = Lanes.word (signed ∘ z) x b := by
  simp only [cost,Lanes.word,Function.comp_apply,mag_eq,column_eq]; rfl

theorem accepts_ok {z : Weights} {b : Box} {P N : ℕ} {x : ℤ}
    (he : (P:ℤ) - N = 2^63-x) (h : accepts z b P N = true) :
    Lanes.check (signed ∘ z) x b = true :=
  let n := N + size z * 268435456
  have e : Lanes.off (signed ∘ z) x = (P:ℤ) - n :=
    by simp only [n,Lanes.off,← he,size_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have f {α : Type} (x : ℕ) (g : ℕ → α) : frcN x g = g x := rfl
  have hh : (Nat.ble n P && Nat.blt (Nat.add (Nat.sub P n) (Nat.mul (size z) 536870912)) (Nat.shiftLeft 1 64) &&
      Nat.beq (Nat.land (cost z b (Nat.sub P n)) high) high) = true := by simpa only [accepts,f,n,Nat.add_eq,Nat.mul_eq] using h
  let ⟨pair,last⟩ := Bool.and_eq_true_iff.mp hh
  let ⟨valid,small⟩ := Bool.and_eq_true_iff.mp pair
  have lo : 0 ≤ Lanes.off (signed ∘ z) x := e.symm ▸ sub_nonneg.mpr (Nat.cast_le.mpr (Nat.ble_eq.mp valid))
  have eq : Nat.sub P n = (Lanes.off (signed ∘ z) x).toNat := by rw [e,Nat.sub_eq]; omega
  have hi : 2^64-(2:ℕ)^63 = 9223372036854775808 := by decide +kernel
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,
      by rw [eq,size_eq] at small; exact small⟩,
      by rw [eq,cost_eq] at last; rw [hi]; exact last⟩

end T22.Price.Quick
