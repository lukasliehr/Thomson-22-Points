import T22.FaceMarkedConclusion
import T22.FaceMarkedRun74
import T22.RankMarkedProof74
import T22.RefGateProof7
import T22.MomentMarkBound74

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid74 : ∀ j, costs witness74 j = true := by decide +kernel
private theorem sum74 : enough book74 job74 units74 := by unfold enough;decide +kernel

theorem closed74 : Solved task74 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word74 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task74.verified⟩
  have f : Forced Y (graph .r12279) word74 := forced_of_check (r:=.r12279) hc task74.verified
  exact conclude book74 job74 bank74 extra74 units74 s hc rows74 paid74 sum74
    costs74 (Band.Tight.scanned book74 job74 allowance74 s rows74 (by decide +kernel) Piece.scan74)
    (gate_total job74 rfl rfl s (gateNonneg74 s)) rfl
    (checked74 s f) (bound74 s hc)

#print axioms closed74
end T22.Moment.Marked
