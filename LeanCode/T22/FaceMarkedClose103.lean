import T22.FaceMarkedConclusion
import T22.FaceMarkedRun103
import T22.RankMarkedProof103
import T22.RefGateProof10
import T22.MomentMarkBound103

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid103 : ∀ j, costs witness103 j = true := by decide +kernel
private theorem sum103 : enough book103 job103 units103 := by unfold enough;decide +kernel

theorem closed103 : Solved task103 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word103 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task103.verified⟩
  have f : Forced Y (graph .r264) word103 := forced_of_check (r:=.r264) hc task103.verified
  exact conclude book103 job103 bank103 extra103 units103 s hc rows103 paid103 sum103
    costs103 (Band.Tight.scanned book103 job103 allowance103 s rows103 (by decide +kernel) Piece.scan103)
    (gate_total job103 rfl rfl s (gateNonneg103 s)) rfl
    (checked103 s f) (bound103 s hc)

#print axioms closed103
end T22.Moment.Marked
