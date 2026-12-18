import T22.FaceMarkedConclusion
import T22.FaceMarkedRun96
import T22.RankMarkedProof96
import T22.RefGateProof9
import T22.MomentMarkBound96

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid96 : ∀ j, costs witness96 j = true := by decide +kernel
private theorem sum96 : enough book96 job96 units96 := by unfold enough;decide +kernel

theorem closed96 : Solved task96 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word96 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task96.verified⟩
  have f : Forced Y (graph .r12279) word96 := forced_of_check (r:=.r12279) hc task96.verified
  have req : Required false Y (graph .r12279) word96 := fun h => (Bool.false_ne_true h).elim
  exact conclude book96 job96 bank96 extra96 units96 s hc rows96 paid96 sum96
    costs96 (Two.scanned book96 job96 false s req rows96 (by decide +kernel) Piece.scan96)
    (gate_total job96 rfl rfl s (gateNonneg96 s)) rfl
    (checked96 s f) (bound96 s hc)

#print axioms closed96
end T22.Moment.Marked
