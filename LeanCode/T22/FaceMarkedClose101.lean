import T22.FaceMarkedConclusion
import T22.FaceMarkedRun101
import T22.RankMarkedProof101
import T22.RefGateProof10
import T22.MomentMarkBound101

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid101 : ∀ j, costs witness101 j = true := by decide +kernel
private theorem sum101 : enough book101 job101 units101 := by unfold enough;decide +kernel

theorem closed101 : Solved task101 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word101 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task101.verified⟩
  have f : Forced Y (graph .r262) word101 := forced_of_check (r:=.r262) hc task101.verified
  exact conclude book101 job101 bank101 extra101 units101 s hc rows101 paid101 sum101
    costs101 (Band.Tight.scanned book101 job101 allowance101 s rows101 (by decide +kernel) Piece.scan101)
    (gate_total job101 rfl rfl s (gateNonneg101 s)) rfl
    (checked101 s f) (bound101 s hc)

#print axioms closed101
end T22.Moment.Marked
