import T22.PriceChunk
import T22.RankRetryNeeded

/-! A previously checked subrange remains valid after any further
deletions verified by the shifted-rank passes. The subset check uses
the full vector of split positions. -/
noncomputable section
namespace T22.Price.Settled
open CAP CAP.Enum Census Replay Dispatch

def Window (a b : ℕ) := ∀ i, a ≤ i → i < b → neededFinal i = true →
    ∃ w, Valid (split.row i) w

def Until (k : ℕ) := Window 0 k

theorem mask : (finalMask &&& afterMask) = finalMask := by decide +kernel

theorem covered {i : ℕ} (h : neededFinal i = true) : neededAfter i = true :=
  have e := congrArg (fun x : ℕ => x.testBit i) mask
  (Bool.and_eq_true_iff.mp ((Nat.testBit_and finalMask afterMask i).symm.trans (e.trans h))).2

theorem narrow {i j : ℕ} (c : Chunk.Closed i j) : Window i j :=
  fun _ hl hu e => c _ hl hu (covered e)

theorem join {i j k : ℕ} (a : Window i j) (b : Window j k) : Window i k :=
  fun n lo hi h =>
    if m : n < j then a n lo m h else b n (le_of_not_gt m) hi h

theorem settle {k : ℕ} (c : Chunk.Closed k 98282) (h : Until k) :
    ∀ i < split.size, neededFinal i = true → ∃ w, Valid (split.row i) w :=
  fun i hi => join h (narrow c) i (Nat.zero_le _) hi

end T22.Price.Settled

