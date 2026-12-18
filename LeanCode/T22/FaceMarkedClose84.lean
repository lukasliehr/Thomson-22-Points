import T22.FaceMarkedConclusion
import T22.FaceMarkedRun84
import T22.RankMarkedProof84
import T22.RefGateProof8
import T22.MomentMarkBound84

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid84 : ∀ j, costs witness84 j = true := by decide +kernel
private theorem sum84 : enough book84 job84 units84 := by unfold enough;decide +kernel

theorem closed84 : Solved task84 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word84 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task84.verified⟩
  have f : Forced Y (graph .r262) word84 := forced_of_check (r:=.r262) hc task84.verified
  exact conclude book84 job84 bank84 extra84 units84 s hc rows84 paid84 sum84
    costs84 (Band.Tight.scanned book84 job84 allowance84 s rows84 (by decide +kernel) Piece.scan84)
    (gate_total job84 rfl rfl s (gateNonneg84 s)) rfl
    (checked84 s f) (bound84 s hc)

#print axioms closed84
end T22.Moment.Marked
