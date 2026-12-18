import T22.FaceMarkedConclusion
import T22.FaceMarkedRun4
import T22.RankMarkedProof4
import T22.RefGateProof0
import T22.MomentMarkBound4

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid4 : ∀ j, costs witness4 j = true := by decide +kernel
private theorem sum4 : enough book4 job4 units4 := by unfold enough;decide +kernel

theorem closed4 : Solved task4 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word4 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task4.verified⟩
  have f : Forced Y (graph .r12279) word4 := forced_of_check (r:=.r12279) hc task4.verified
  have req : Required false Y (graph .r12279) word4 := fun h => (Bool.false_ne_true h).elim
  exact conclude book4 job4 bank4 extra4 units4 s hc rows4 paid4 sum4
    costs4 (Swift.scanned book4 job4 false s req rows4 blank4 Piece.scan4)
    (gate_total job4 rfl rfl s (gateNonneg4 s)) rfl
    (checked4 s f) (bound4 s hc)

#print axioms closed4
end T22.Moment.Marked
