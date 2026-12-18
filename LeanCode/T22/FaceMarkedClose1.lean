import T22.FaceMarkedConclusion
import T22.FaceMarkedRun1
import T22.RankMarkedProof1
import T22.RefGateProof0
import T22.MomentMarkBound1

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid1 : ∀ j, costs witness1 j = true := by decide +kernel
private theorem sum1 : enough book1 job1 units1 := by unfold enough;decide +kernel

theorem closed1 : Solved task1 := by
  intro Y hy hc
  have s : Setup Y (graph .r12280) word1 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task1.verified⟩
  have f : Forced Y (graph .r12280) word1 := forced_of_check (r:=.r12280) hc task1.verified
  have req : Required false Y (graph .r12280) word1 := fun h => (Bool.false_ne_true h).elim
  exact conclude book1 job1 bank1 extra1 units1 s hc rows1 paid1 sum1
    costs1 (Swift.scanned book1 job1 false s req rows1 blank1 Piece.scan1)
    (gate_total job1 rfl rfl s (gateNonneg1 s)) rfl
    (checked1 s f) (bound1 s hc)

#print axioms closed1
end T22.Moment.Marked
