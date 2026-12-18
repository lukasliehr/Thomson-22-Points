import T22.LocalStrongPackedRatio

/-! Check every signed table coefficient's size in one operation per column. -/
namespace T22.Packed

open CAP Finset

def columnOK (m a : ℕ) : Bool :=
  decide (a < 2^(64*m)) && ((a &&& ((2^64-2^29) * ones 64 m)) == 0)

def unpack (a j : ℕ) : ℤ := (slot 64 a j : ℤ) - 2^28

def unbias (m a : ℕ) : ℤ := (a : ℤ) - 2^28 * (ones 64 m : ℤ)

variable {m a : ℕ}

theorem column_bound (h : columnOK m a = true) {j : ℕ} (hj : j < m) :
    |unpack a j| ≤ 2^28 := by
  simp only [columnOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact
    let hv := slots_lt_of_and_hi 64 29 m (slot 64 a) (by decide)
      (fun k _ => slot_lt 64 a k)
      (by simpa only [packSum_slot 64 m a h.1, ones_eq 64 m (by decide)] using h.2) j hj
    abs_le.mpr (show -(2:ℤ)^28 ≤ (slot 64 a j : ℤ) - 2^28 ∧
      (slot 64 a j : ℤ) - 2^28 ≤ 2^28 from by omega)

theorem column_sum (h : columnOK m a = true) :
    unbias m a = ∑ j ∈ range m, unpack a j * 2^(64*j) :=
  let ha : a < 2^(64*m) := of_decide_eq_true ((Bool.and_eq_true ..).mp h).1
  let he : (a : ℤ) = (packSum 64 m (slot 64 a) : ℤ) :=
    congrArg (fun n : ℕ => (n : ℤ)) (packSum_slot 64 m a ha).symm
  by
    simp only [unbias, unpack, ones_eq 64 m (by decide), sub_mul, sum_sub_distrib]
    rw [he]
    simp [packSum, mul_sum]




end T22.Packed
