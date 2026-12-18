import T22.FaceMarkedConclusion
import T22.FaceMarkedRun108
import T22.RankMarkedProof108
import T22.RefGateProof10
import T22.MomentMarkBound108

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid108 : ∀ j, costs witness108 j = true := by decide +kernel
private theorem sum108 : enough book108 job108 units108 := by unfold enough;decide +kernel

theorem closed108 : Solved task108 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word108 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task108.verified⟩
  have f : Forced Y (graph .r262) word108 := forced_of_check (r:=.r262) hc task108.verified
  exact conclude book108 job108 bank108 extra108 units108 s hc rows108 paid108 sum108
    costs108 (Band.Tight.scanned book108 job108 allowance108 s rows108 (by decide +kernel) Piece.scan108)
    (gate_total job108 rfl rfl s (gateNonneg108 s)) rfl
    (checked108 s f) (bound108 s hc)

#print axioms closed108
end T22.Moment.Marked
