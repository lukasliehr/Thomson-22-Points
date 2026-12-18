import T22.FaceMarkedConclusion
import T22.FaceMarkedRun21
import T22.RankMarkedProof21
import T22.RefGateProof2
import T22.MomentMarkBound21

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid21 : ∀ j, costs witness21 j = true := by decide +kernel
private theorem sum21 : enough book21 job21 units21 := by unfold enough;decide +kernel

theorem closed21 : Solved task21 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word21 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task21.verified⟩
  have f : Forced Y (graph .r264) word21 := forced_of_check (r:=.r264) hc task21.verified
  have req : Required false Y (graph .r264) word21 := fun h => (Bool.false_ne_true h).elim
  exact conclude book21 job21 bank21 extra21 units21 s hc rows21 paid21 sum21
    costs21 (Two.scanned book21 job21 false s req rows21 (by decide +kernel) Piece.scan21)
    (gate_total job21 rfl rfl s (gateNonneg21 s)) rfl
    (checked21 s f) (bound21 s hc)

#print axioms closed21
end T22.Moment.Marked
