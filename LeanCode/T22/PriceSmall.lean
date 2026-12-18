import T22.PriceComplete
import T22.RankSmallNeeded

/-! A last filtered suffix can use any already checked wider mask.
All local bits of a new batch are checked at their original positions. -/
noncomputable section
namespace T22.Price.Small
open CAP CAP.Enum Census Replay Dispatch Chunk

def Window (a b : ℕ) := ∀ i, a ≤ i → i < b → neededSmall i = true →
    ∃ w, Valid (split.row i) w

def Until (k : ℕ) := Window 0 k

theorem mask : (smallMask &&& finalMask) = smallMask := by decide +kernel

theorem covered {i : ℕ} (h : neededSmall i = true) : neededFinal i = true :=
  have e := congrArg (fun x : ℕ => x.testBit i) mask
  (Bool.and_eq_true_iff.mp ((Nat.testBit_and smallMask finalMask i).symm.trans (e.trans h))).2

theorem narrow {i j : ℕ} (c : Settled.Window i j) : Window i j :=
  fun _ hl hu e => c _ hl hu (covered e)

theorem join {i j k : ℕ} (a : Window i j) (b : Window j k) : Window i k :=
  fun n lo hi h =>
    if m : n < j then a n lo m h else b n (le_of_not_gt m) hi h

theorem settle {k : ℕ} (c : Window k 98282) (h : Until k) :
    ∀ i < split.size, neededSmall i = true → ∃ w, Valid (split.row i) w :=
  fun i hi => join h c i (Nat.zero_le _) hi

def block (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) ((smallMask >>> a) &&& CAP.mask (b-a)) &&
    allList (fun e => Nat.ble a e.1 && Settled.each e) xs
theorem checked {a b : ℕ} {xs : List Entry} (h : block a b xs = true) : Window a b :=
  let ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  fun i lo hi t =>
    have hit : (ids a xs).testBit (i-a) = true := by
      rw [Nat.beq_eq.mp h₀, Nat.testBit_and, Nat.testBit_shiftRight, mask_eq,
        Nat.testBit_two_pow_sub_one, Nat.add_sub_of_le lo, decide_eq_true (by omega : i-a < b-a)]
      exact Bool.and_eq_true_iff.mpr ⟨t,rfl⟩
    let ⟨x,hx,eq⟩ := Chunk.lookup a _ xs hit
    let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h₁ x hx)
    have ne := Nat.ble_eq.mp he
    have same : x.1 = i := by omega
    have hpay : Settled.test (split.row x.1) x.2.2 x.2.1 = true :=
      by simpa only [Settled.each,T22.Packed.Fast.force] using hp
    (congrArg (fun y => ∃ v, Valid (split.row y) v) same).mp (Settled.sound hpay)

end T22.Price.Small
