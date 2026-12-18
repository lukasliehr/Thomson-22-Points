import T22.FaceMarkedConclusion
import T22.FaceMarkedRun68
import T22.RankMarkedProof68
import T22.RefGateProof6
import T22.MomentMarkBound68

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid68 : ∀ j, costs witness68 j = true := by decide +kernel
private theorem sum68 : enough book68 job68 units68 := by unfold enough;decide +kernel

theorem closed68 : Solved task68 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word68 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task68.verified⟩
  have f : Forced Y (graph .r264) word68 := forced_of_check (r:=.r264) hc task68.verified
  exact conclude book68 job68 bank68 extra68 units68 s hc rows68 paid68 sum68
    costs68 (Band.Tight.scanned book68 job68 allowance68 s rows68 (by decide +kernel) Piece.scan68)
    (gate_total job68 rfl rfl s (gateNonneg68 s)) rfl
    (checked68 s f) (bound68 s hc)

#print axioms closed68
end T22.Moment.Marked
