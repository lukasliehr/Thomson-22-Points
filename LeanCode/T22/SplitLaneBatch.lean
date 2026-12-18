import T22.SplitLaneCharge
import T22.SplitResult

/-! Evaluate the lane proof on a contiguous interval of graph codes. -/
noncomputable section
namespace T22.Split.Lanes
open Layers CAP.Enum

variable {a : Flat} {lo hi : ℕ}

def trial (a : Flat) (lo len : ℕ) :=
  allBelow (fun j => use (a.row (Nat.add lo j)) reject) len

theorem reject_batch (h : trial a lo (hi-lo) = true) :
    Rejected a lo hi :=
  fun j jl ju =>
    have test := (allBelow_iff _ _).mp h (j-lo) (by omega)
    have e : reject (a.row j) = true := by
      simpa only [use_eq,Nat.add_eq,Nat.add_sub_of_le jl] using test
    reject_ok (decorated_layout _) e

end T22.Split.Lanes
#print axioms T22.Split.Lanes.reject_batch
