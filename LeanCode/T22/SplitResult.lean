import T22.SplitOrbits
import T22.SplitPlanStep
import T22.SplitBill

/-! Batch the final scalar calculation in small ranges and compose
existing pivot checks with the stronger comparison at equal valence. -/
noncomputable section
namespace T22.Split
open Layers CAP.Enum

variable {a : Flat} {n q lo mid hi : ℕ}

def Rejected (a : Flat) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → ExactEndpoint 8 (a.row j)

def tally (a : Flat) (lo len : ℕ) :=
  allBelow (fun j => use (a.row (Nat.add lo j)) (Terminal.reject 8)) len

theorem Rejected.of_tally (h : tally a lo (hi-lo) = true) :
    Rejected a lo hi :=
  fun j jl ju =>
    have test := (allBelow_iff _ _).mp h (j-lo) (by omega)
    have e : Terminal.reject 8 (a.row j) = true := by
      simpa only [use_eq,Nat.add_eq,Nat.add_sub_of_le jl] using test
    Terminal.reject_ok (decorated_layout _) e

theorem Rejected.join (h : Rejected a lo mid) (k : Rejected a mid hi) :
    Rejected a lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun m => k j m ju

theorem Rejected.finish (h : Rejected a 0 a.size) : Possible 22 a.list :=
  fun _ hg _ =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hg
    PrunePlan.stop (.stop (.endRow (e ▸ h j (Nat.zero_le _) (List.mem_range.mp hj))))

theorem PlanStep.prune (h : PlanStep n q) : PrunePlan n q := by
  induction h with
  | stop t => exact .stop t
  | descend hn children op _ ih =>
    exact .descend hn children
      ⟨op.1,fun hv i hi live => op.2 hv i hi (fun x => live (.inl x))⟩ ih

theorem Advanceable.prune {src : List Graph} (h : Advanceable n src) : Possible n src :=
  fun _ hm b => (h _ hm b).prune

end T22.Split
#print axioms T22.Split.Rejected.finish
#print axioms T22.Split.Advanceable.prune
