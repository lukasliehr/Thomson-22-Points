import T22.FaceMarkedConclusion
import T22.FaceMarkedRun20
import T22.RankMarkedProof20
import T22.RefGateProof2
import T22.MomentMarkBound20

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid20 : ∀ j, costs witness20 j = true := by decide +kernel
private theorem sum20 : enough book20 job20 units20 := by unfold enough;decide +kernel

theorem closed20 : Solved task20 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word20 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task20.verified⟩
  have f : Forced Y (graph .r264) word20 := forced_of_check (r:=.r264) hc task20.verified
  have req : Required false Y (graph .r264) word20 := fun h => (Bool.false_ne_true h).elim
  exact conclude book20 job20 bank20 extra20 units20 s hc rows20 paid20 sum20
    costs20 (Two.scanned book20 job20 false s req rows20 (by decide +kernel) Piece.scan20)
    (gate_total job20 rfl rfl s (gateNonneg20 s)) rfl
    (checked20 s f) (bound20 s hc)

#print axioms closed20
end T22.Moment.Marked
