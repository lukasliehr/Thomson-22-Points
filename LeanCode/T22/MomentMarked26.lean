import T22.MomentPlans

/-! The upper double-insertion branch was priced with nonedge ranges
computed before tightening product (0,6). Reuse the lower branch's
nonedge witnesses and take the actual upper cut on this one pair. -/
noncomputable section
namespace T22.Moment.Interval
open Endgame
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

def base26 : ℕ :=
  (word27 &&& (CAP.mask (40*484) - ((CAP.mask 40) <<< (40*132)))) |||
    ((CAP.slot 40 word26 132) <<< (40*132))

theorem cover_base26 : check .r264 (rules264[8]' (by decide +kernel)) base26 = true :=
  by decide +kernel

def pricing26 : Prescription .r264 :=
  ⟨seed264[8]' (by decide +kernel),base26,cover_base26,alone _ _,0,0,30,17⟩

end T22.Moment.Interval
