import T22.FaceMarkedConclusion
import T22.FaceMarkedRun79
import T22.RankMarkedProof79
import T22.RefGateProof7
import T22.MomentMarkBound79

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid79 : ∀ j, costs witness79 j = true := by decide +kernel
private theorem sum79 : enough book79 job79 units79 := by unfold enough;decide +kernel

theorem closed79 : Solved task79 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word79 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task79.verified⟩
  have f : Forced Y (graph .r12279) word79 := forced_of_check (r:=.r12279) hc task79.verified
  have req : Required false Y (graph .r12279) word79 := fun h => (Bool.false_ne_true h).elim
  exact conclude book79 job79 bank79 extra79 units79 s hc rows79 paid79 sum79
    costs79 (Swift.scanned book79 job79 false s req rows79 (by decide +kernel) Piece.scan79)
    (gate_total job79 rfl rfl s (gateNonneg79 s)) rfl
    (checked79 s f) (bound79 s hc)

#print axioms closed79
end T22.Moment.Marked
