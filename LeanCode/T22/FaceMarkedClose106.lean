import T22.FaceMarkedConclusion
import T22.FaceMarkedRun106
import T22.RankMarkedProof106
import T22.RefGateProof10
import T22.MomentMarkBound106

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid106 : ∀ j, costs witness106 j = true := by decide +kernel
private theorem sum106 : enough book106 job106 units106 := by unfold enough;decide +kernel

theorem closed106 : Solved task106 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word106 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task106.verified⟩
  have f : Forced Y (graph .r262) word106 := forced_of_check (r:=.r262) hc task106.verified
  exact conclude book106 job106 bank106 extra106 units106 s hc rows106 paid106 sum106
    costs106 (Band.Tight.scanned book106 job106 allowance106 s rows106 (by decide +kernel) Piece.scan106)
    (gate_total job106 rfl rfl s (gateNonneg106 s)) rfl
    (checked106 s f) (bound106 s hc)

#print axioms closed106
end T22.Moment.Marked
