import T22.FaceMarkedConclusion
import T22.FaceMarkedRun71
import T22.RankMarkedProof71
import T22.RefGateProof7
import T22.MomentMarkBound71

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid71 : ∀ j, costs witness71 j = true := by decide +kernel
private theorem sum71 : enough book71 job71 units71 := by unfold enough;decide +kernel

theorem closed71 : Solved task71 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word71 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task71.verified⟩
  have f : Forced Y (graph .r264) word71 := forced_of_check (r:=.r264) hc task71.verified
  exact conclude book71 job71 bank71 extra71 units71 s hc rows71 paid71 sum71
    costs71 (Band.Tight.scanned book71 job71 allowance71 s rows71 (by decide +kernel) Piece.scan71)
    (gate_total job71 rfl rfl s (gateNonneg71 s)) rfl
    (checked71 s f) (bound71 s hc)

#print axioms closed71
end T22.Moment.Marked
