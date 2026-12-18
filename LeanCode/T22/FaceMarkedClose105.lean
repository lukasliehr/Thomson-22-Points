import T22.FaceMarkedConclusion
import T22.FaceMarkedRun105
import T22.RankMarkedProof105
import T22.RefGateProof10
import T22.MomentMarkBound105

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid105 : ∀ j, costs witness105 j = true := by decide +kernel
private theorem sum105 : enough book105 job105 units105 := by unfold enough;decide +kernel

theorem closed105 : Solved task105 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word105 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task105.verified⟩
  have f : Forced Y (graph .r262) word105 := forced_of_check (r:=.r262) hc task105.verified
  exact conclude book105 job105 bank105 extra105 units105 s hc rows105 paid105 sum105
    costs105 (Band.Tight.scanned book105 job105 allowance105 s rows105 (by decide +kernel) Piece.scan105)
    (gate_total job105 rfl rfl s (gateNonneg105 s)) rfl
    (checked105 s f) (bound105 s hc)

#print axioms closed105
end T22.Moment.Marked
