import T22.FaceMarkedConclusion
import T22.FaceMarkedRun86
import T22.RankMarkedProof86
import T22.RefGateProof8
import T22.MomentMarkBound86

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid86 : ∀ j, costs witness86 j = true := by decide +kernel
private theorem sum86 : enough book86 job86 units86 := by unfold enough;decide +kernel

theorem closed86 : Solved task86 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word86 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task86.verified⟩
  have f : Forced Y (graph .r12279) word86 := forced_of_check (r:=.r12279) hc task86.verified
  have req : Required false Y (graph .r12279) word86 := fun h => (Bool.false_ne_true h).elim
  exact conclude book86 job86 bank86 extra86 units86 s hc rows86 paid86 sum86
    costs86 (Two.scanned book86 job86 false s req rows86 (by decide +kernel) Piece.scan86)
    (gate_total job86 rfl rfl s (gateNonneg86 s)) rfl
    (checked86 s f) (bound86 s hc)

#print axioms closed86
end T22.Moment.Marked
