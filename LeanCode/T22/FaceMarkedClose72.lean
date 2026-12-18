import T22.FaceMarkedConclusion
import T22.FaceMarkedRun72
import T22.RankMarkedProof72
import T22.RefGateProof7
import T22.MomentMarkBound72

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid72 : ∀ j, costs witness72 j = true := by decide +kernel
private theorem sum72 : enough book72 job72 units72 := by unfold enough;decide +kernel

theorem closed72 : Solved task72 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word72 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task72.verified⟩
  have f : Forced Y (graph .r12279) word72 := forced_of_check (r:=.r12279) hc task72.verified
  have req : Required false Y (graph .r12279) word72 := fun h => (Bool.false_ne_true h).elim
  exact conclude book72 job72 bank72 extra72 units72 s hc rows72 paid72 sum72
    costs72 (Swift.scanned book72 job72 false s req rows72 compact_blank72 Piece.scan72)
    (gate_total job72 rfl rfl s (gateNonneg72 s)) rfl
    (checked72 s f) (bound72 s hc)

#print axioms closed72
end T22.Moment.Marked
