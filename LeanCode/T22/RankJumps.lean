import T22.DirectEnvelope
import CAP.Core.PackedLinSound

/-! Adjacent comparisons at jump points certify all integer slopes.
Unused and out-of-band slots return zero. -/
noncomputable section
namespace T22.Rank.Direct.Curve
open CAP CAP.Enum Bank

abbrev get (b i : ℕ) := slot 144 b i
def x (w : ℕ) : ℕ := Nat.shiftRight (slope w) 5
def y (w : ℕ) : ℤ := (intercept w:ℤ) - offset + ((slope w:ℤ) - 32768)*Bin.biasZ
def value (w z : ℕ) : ℕ := Nat.add (Nat.mul (slope w) z) (intercept w)
def gain (w z : ℕ) : ℤ := (value w z:ℤ) - 32768*z
def checkKnot (w : ℕ) :=
  Nat.beq (slope w) (Nat.shiftLeft (x w) 5) && Nat.ble (2^47) (intercept w)

def jump (a b : ℕ) :=
  Nat.blt (slope a) (slope b) &&
   (Nat.ble (low b) (low a) && (Nat.ble (high b) (high a) &&
    (Nat.ble (value a (low a)) (value b (low a)) &&
     Nat.ble (value b (high b)) (value a (high b)))))

def ordered (b n : ℕ) :=
  Nat.blt b (Nat.shiftLeft 1 (144*(n+1))) &&
   (allBelow (fun i => checkKnot (get b i)) (n+1) &&
    allBelow (fun i => jump (get b i) (get b (i+1))) n)

private theorem shl (n k : ℕ) : Nat.shiftLeft n k = n*2^k := Nat.shiftLeft_eq n k

theorem checkKnot.mul {w : ℕ} (h : checkKnot w = true) : slope w = 32*x w :=
  (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).1).trans
    (by rw [shl, Nat.mul_comm]; rfl)

theorem checkKnot.bound {w z : ℕ} (h : checkKnot w = true) (hz : z < 2^32) :
    Nat.shiftLeft z 15 ≤ value w z :=
  have hlo : 2^47 ≤ intercept w := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2
  (show Nat.shiftLeft z 15 ≤ 2^47 by rw [shl]; omega).trans
    (hlo.trans (Nat.le_add_left _ _))

theorem checkKnot.formula {w z : ℕ} (h : checkKnot w = true) :
    gain w z - (offset:ℤ) = y w + 32*((z:ℤ)-Bin.biasZ)*((x w:ℤ)-1024) := by
  simp [gain, value, y, checkKnot.mul h]
  ring

theorem jump.forward {a b z : ℕ} (h : jump a b = true) (hz : low a ≤ z) :
    low b ≤ z ∧ value a z ≤ value b z := by
  simp only [jump,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have d := Nat.mul_le_mul_right (z-low a) h.1.le
  have t : z = low a + (z-low a) := (Nat.add_sub_of_le hz).symm
  exact ⟨h.2.1.trans hz, by
    rw [t, value, value, Nat.mul_eq, Nat.mul_eq, Nat.mul_add, Nat.mul_add]
    have h1 : slope a * low a + intercept a ≤ slope b * low a + intercept b := h.2.2.2.1
    simp only [Nat.add_eq]
    omega⟩

theorem jump.backward {a b z : ℕ} (h : jump a b = true) (hz : z ≤ high b) :
    z ≤ high a ∧ value b z ≤ value a z := by
  simp only [jump,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  have d := Nat.mul_le_mul_right (high b-z) h.1.le
  have t : high b = z + (high b-z) := (Nat.add_sub_of_le hz).symm
  have h1 : slope b * high b + intercept b ≤ slope a * high b + intercept a := h.2.2.2.2
  rw [t, Nat.mul_add, Nat.mul_add] at h1
  exact ⟨hz.trans h.2.2.1, by simp only [value,Nat.add_eq,Nat.mul_eq]; omega⟩

variable {b n : ℕ}
theorem ordered.knot (h : ordered b n = true) {i : ℕ} (hi : i ≤ n) :
    checkKnot (get b i) = true :=
  (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1 _ (Nat.lt_succ_of_le hi)

theorem ordered.adj (h : ordered b n = true) {i : ℕ} (hi : i < n) :
    jump (get b i) (get b (i+1)) = true :=
  (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 _ hi

theorem ordered.between (h : ordered b n = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) (z : ℕ) :
    (low (get b i) ≤ z → low (get b j) ≤ z ∧ value (get b i) z ≤ value (get b j) z) ∧
    (z ≤ high (get b j) → z ≤ high (get b i) ∧ value (get b j) z ≤ value (get b i) z) := by
  induction hij with
  | refl => exact ⟨fun hz => ⟨hz,le_rfl⟩, fun hz => ⟨hz,le_rfl⟩⟩
  | @step j _ ih =>
    have f := ih (Nat.le_of_succ_le hj)
    have p := ordered.adj h hj
    exact ⟨fun hz =>
      let ⟨lo,hv⟩ := f.1 hz
      let ⟨lo',hv'⟩ := jump.forward p lo
      ⟨lo',hv.trans hv'⟩,
      fun hz =>
      let ⟨hi,hv⟩ := jump.backward p hz
      let ⟨hi',hv'⟩ := f.2 hi
      ⟨hi',hv.trans hv'⟩⟩

theorem bid_eq (w z : ℕ) :
    bid z w = if low w ≤ z ∧ z ≤ high w then value w z - Nat.shiftLeft z 15 else 0 :=
  by
    unfold bid
    by_cases h : low w ≤ z ∧ z ≤ high w
    · rw [if_pos h, show (Nat.ble (low w) z && Nat.ble z (high w)) = true by
           simpa only [Bool.and_eq_true, Nat.ble_eq] using h]
      rfl
    · rw [if_neg h, show (Nat.ble (low w) z && Nat.ble z (high w)) = false by
           simpa only [← Bool.not_eq_true, Bool.and_eq_true, Nat.ble_eq] using h]

theorem ordered.bound (h : ordered b n = true) {z : ℕ} (hz : z < 2^32)
    (pos : ℕ) {i : ℕ} (hi : i ≤ n) :
    (bid z (get b pos):ℤ) - offset ≤ y (get b i) + 32*((z:ℤ)-Bin.biasZ)*((x (get b i):ℤ)-1024) :=
  have hk := ordered.knot h hi
  have bound : bid z (get b pos) ≤ value (get b i) z - Nat.shiftLeft z 15 := by
    rw [bid_eq]
    split_ifs with hp
    · by_cases hl : pos ≤ n
      · exact Nat.sub_le_sub_right ((le_total pos i).elim
           (fun le => ((ordered.between h le hi z).1 hp.1).2)
           (fun le => ((ordered.between h le hl z).2 hp.2).2)) _
      · have small : b < 2^(144*(n+1)) :=
          (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1).trans_eq (Nat.one_shiftLeft _)
        rw [show get b pos = 0 from slot_eq_zero_of_lt _ _ _ _ small (by omega)]
        have e : value 0 z = 0 := by simp [value, show Bank.slope 0 = 0 by decide, show intercept 0 = 0 by decide]
        rw [e, Nat.zero_sub]
        exact Nat.zero_le _
    · exact Nat.zero_le _
  have hc := (Int.ofNat_le.mpr bound)
  by
    rw [Int.ofNat_sub (checkKnot.bound hk hz), shl, Nat.cast_mul] at hc
    rw [← checkKnot.formula hk]
    exact sub_le_sub_right (show (bid z (get b pos):ℤ) ≤ gain (get b i) z from
       by simpa [gain, mul_comm] using! hc) _

end T22.Rank.Direct.Curve
