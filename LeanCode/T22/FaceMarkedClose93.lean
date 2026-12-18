import T22.FaceMarkedConclusion
import T22.FaceMarkedRun93
import T22.RankMarkedProof93
import T22.RefGateProof9
import T22.MomentMarkBound93

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid93 : ∀ j, costs witness93 j = true := by decide +kernel
private theorem sum93 : enough book93 job93 units93 := by unfold enough;decide +kernel

theorem closed93 : Solved task93 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word93 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task93.verified⟩
  have f : Forced Y (graph .r264) word93 := forced_of_check (r:=.r264) hc task93.verified
  have req : Required false Y (graph .r264) word93 := fun h => (Bool.false_ne_true h).elim
  exact conclude book93 job93 bank93 extra93 units93 s hc rows93 paid93 sum93
    costs93 (Two.scanned book93 job93 false s req rows93 (by decide +kernel) Piece.scan93)
    (gate_total job93 rfl rfl s (gateNonneg93 s)) rfl
    (checked93 s f) (bound93 s hc)

#print axioms closed93
end T22.Moment.Marked
