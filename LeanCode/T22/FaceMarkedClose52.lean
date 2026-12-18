import T22.FaceMarkedConclusion
import T22.FaceMarkedRun52
import T22.RankMarkedProof52
import T22.RefGateProof5
import T22.MomentMarkBound52

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid52 : ∀ j, costs witness52 j = true := by decide +kernel
private theorem sum52 : enough book52 job52 units52 := by unfold enough;decide +kernel

theorem closed52 : Solved task52 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word52 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task52.verified⟩
  have f : Forced Y (graph .r12279) word52 := forced_of_check (r:=.r12279) hc task52.verified
  exact conclude book52 job52 bank52 extra52 units52 s hc rows52 paid52 sum52
    costs52 (Band.Tight.scanned book52 job52 allowance52 s rows52 (by decide +kernel) Piece.scan52)
    (gate_total job52 rfl rfl s (gateNonneg52 s)) rfl
    (checked52 s f) (bound52 s hc)

#print axioms closed52
end T22.Moment.Marked
