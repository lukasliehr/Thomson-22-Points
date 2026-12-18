import T22.DirectSpread

/-! An arithmetic out-of-range penalty exactly computes the conservative
price of a proposed supporting leaf without a branch. -/
noncomputable section
namespace T22.Rank.Direct.Row
open CAP CAP.PSD Finset Fast Bank

def bid (s m : ℕ) :=
  Nat.sub
    (Nat.add (intercept m) (Nat.mul (slope m) s))
    (Nat.add (Nat.shiftLeft s 15) (Nat.shiftLeft (Nat.add (Nat.sub (low m) s)
      (Nat.sub s (high m))) 64))

theorem bid_shape (s m : ℕ) : bid s m =
    intercept m + slope m * s - ((s <<< 15) + ((low m - s + (s-high m)) <<< 64)) := rfl

private theorem pair_bound {m s : ℕ} (hm : m < 2^144) (hs : s < 2^32) :
    intercept m + slope m * s < 2^64 := by
  have hb : intercept m < 2^63 := by
    change (m >>> 81) < _
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
    exact hm
  have ha : slope m < 2^17 := slot_lt _ _ _
  exact (Nat.add_lt_add hb (Nat.mul_lt_mul'' ha hs)).trans (by decide)

theorem bid_eq {m s : ℕ} (hm : m < 2^144) (hs : s < 2^32) :
    bid s m = Bank.bid s m := by
  rw [bid_shape,Bank.bid]
  cases h : Nat.ble (low m) s && Nat.ble s (high m)
  · have hb := pair_bound hm hs
    have ha : 0 < low m - s + (s - high m) := by
      rw [Bool.eq_false_iff,Ne,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
      omega
    change _ = 0
    rw [Nat.shiftLeft_eq (low m - s + (s - high m))]
    omega
  · simp only [Bool.and_eq_true,Nat.ble_eq] at h
    rw [Nat.sub_eq_zero_of_le h.1,Nat.sub_eq_zero_of_le h.2,zero_add,Nat.zero_shiftLeft,
      add_zero,add_comm]
    rfl

end T22.Rank.Direct.Row
