import T22.FaceMarkedConclusion
import T22.FaceMarkedRun53
import T22.RankMarkedProof53
import T22.RefGateProof5
import T22.MomentMarkBound53

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid53 : ∀ j, costs witness53 j = true := by decide +kernel
private theorem sum53 : enough book53 job53 units53 := by unfold enough;decide +kernel

theorem closed53 : Solved task53 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word53 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task53.verified⟩
  have f : Forced Y (graph .r12279) word53 := forced_of_check (r:=.r12279) hc task53.verified
  exact conclude book53 job53 bank53 extra53 units53 s hc rows53 paid53 sum53
    costs53 (Band.Tight.scanned book53 job53 allowance53 s rows53 (by decide +kernel) Piece.scan53)
    (gate_total job53 rfl rfl s (gateNonneg53 s)) rfl
    (checked53 s f) (bound53 s hc)

#print axioms closed53
end T22.Moment.Marked
