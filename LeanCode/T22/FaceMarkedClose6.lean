import T22.FaceMarkedConclusion
import T22.FaceMarkedRun6
import T22.RankMarkedProof6
import T22.RefGateProof0
import T22.MomentMarkBound6

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid6 : ∀ j, costs witness6 j = true := by decide +kernel
private theorem sum6 : enough book6 job6 units6 := by unfold enough;decide +kernel

theorem closed6 : Solved task6 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word6 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task6.verified⟩
  have f : Forced Y (graph .r12279) word6 := forced_of_check (r:=.r12279) hc task6.verified
  have req : Required false Y (graph .r12279) word6 := fun h => (Bool.false_ne_true h).elim
  exact conclude book6 job6 bank6 extra6 units6 s hc rows6 paid6 sum6
    costs6 (Two.scanned book6 job6 false s req rows6 (by decide +kernel) Piece.scan6)
    (gate_total job6 rfl rfl s (gateNonneg6 s)) rfl
    (checked6 s f) (bound6 s hc)

#print axioms closed6
end T22.Moment.Marked
