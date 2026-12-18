import T22.MomentScreenSound
import T22.MomentScreenChecks

/-! Exact degree screen on all 399,540 order-18 entries.
Only 48,417 indices survive outside the specialized branches. -/
noncomputable section
namespace T22.Split.Filter18
open Layers T22.Rank.Labels Finset

theorem checked : Verified := fun _ h => verified h

theorem allowed_iff {j : ℕ} (hj : j < flat18.size) :
    allowed j ↔ (∀ v, (hood (edge (flat18.row j)) v).card ≤ 7) ∧
      fours (edge (flat18.row j)) ≤ 5 :=
  (at_index checked hj).trans (and_congr none_high (by omega))

theorem admission (j : ℕ) (hj : j < 399540)
    (cap : Restrict.Bounds 3 0 18 (edge (flat18.row j)))
    (bound : JointLimit 3 18 (edge (flat18.row j))) :
    allowed j ∨ Joint.Critical j ∨ Three.Dormant j :=
  sound checked hj cap bound

theorem countAllowed :
    ((range 399540).filter allowed).card = 48417 :=
  card_ok checked count_verified

end T22.Split.Filter18
#print axioms T22.Split.Filter18.allowed_iff
#print axioms T22.Split.Filter18.admission
#print axioms T22.Split.Filter18.countAllowed
