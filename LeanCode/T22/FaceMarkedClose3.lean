import T22.FaceMarkedConclusion
import T22.FaceMarkedRun3
import T22.RankMarkedProof3
import T22.RefGateProof0
import T22.MomentMarkBound3

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid3 : ∀ j, costs witness3 j = true := by decide +kernel
private theorem sum3 : enough book3 job3 units3 := by unfold enough;decide +kernel

theorem closed3 : Solved task3 := by
  intro Y hy hc
  have s : Setup Y (graph .r454) word3 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task3.verified⟩
  have f : Forced Y (graph .r454) word3 := forced_of_check (r:=.r454) hc task3.verified
  have req : Required false Y (graph .r454) word3 := fun h => (Bool.false_ne_true h).elim
  exact conclude book3 job3 bank3 extra3 units3 s hc rows3 paid3 sum3
    costs3 (Swift.scanned book3 job3 false s req rows3 blank3 Piece.scan3)
    (gate_total job3 rfl rfl s (gateNonneg3 s)) rfl
    (checked3 s f) (bound3 s hc)

#print axioms closed3
end T22.Moment.Marked
