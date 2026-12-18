import T22.FaceMarkedConclusion
import T22.FaceMarkedRun100
import T22.RankMarkedProof100
import T22.RefGateProof10
import T22.MomentMarkBound100

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid100 : ∀ j, costs witness100 j = true := by decide +kernel
private theorem sum100 : enough book100 job100 units100 := by unfold enough;decide +kernel

theorem closed100 : Solved task100 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word100 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task100.verified⟩
  have f : Forced Y (graph .r264) word100 := forced_of_check (r:=.r264) hc task100.verified
  exact conclude book100 job100 bank100 extra100 units100 s hc rows100 paid100 sum100
    costs100 (Band.Tight.scanned book100 job100 allowance100 s rows100 (by decide +kernel) Piece.scan100)
    (gate_total job100 rfl rfl s (gateNonneg100 s)) rfl
    (checked100 s f) (bound100 s hc)

#print axioms closed100
end T22.Moment.Marked
