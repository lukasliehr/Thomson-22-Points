import T22.FaceMarkedConclusion
import T22.FaceMarkedRun87
import T22.RankMarkedProof87
import T22.RefGateProof8
import T22.MomentMarkBound87

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid87 : ∀ j, costs witness87 j = true := by decide +kernel
private theorem sum87 : enough book87 job87 units87 := by unfold enough;decide +kernel

theorem closed87 : Solved task87 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word87 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task87.verified⟩
  have f : Forced Y (graph .r264) word87 := forced_of_check (r:=.r264) hc task87.verified
  have req : Required false Y (graph .r264) word87 := fun h => (Bool.false_ne_true h).elim
  exact conclude book87 job87 bank87 extra87 units87 s hc rows87 paid87 sum87
    costs87 (Two.scanned book87 job87 false s req rows87 (by decide +kernel) Piece.scan87)
    (gate_total job87 rfl rfl s (gateNonneg87 s)) rfl
    (checked87 s f) (bound87 s hc)

#print axioms closed87
end T22.Moment.Marked
