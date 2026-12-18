import T22.FaceMarkedConclusion
import T22.FaceMarkedRun83
import T22.RankMarkedProof83
import T22.RefGateProof8
import T22.MomentMarkBound83

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid83 : ∀ j, costs witness83 j = true := by decide +kernel
private theorem sum83 : enough book83 job83 units83 := by unfold enough;decide +kernel

theorem closed83 : Solved task83 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word83 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task83.verified⟩
  have f : Forced Y (graph .r262) word83 := forced_of_check (r:=.r262) hc task83.verified
  exact conclude book83 job83 bank83 extra83 units83 s hc rows83 paid83 sum83
    costs83 (Band.Tight.scanned book83 job83 allowance83 s rows83 (by decide +kernel) Piece.scan83)
    (gate_total job83 rfl rfl s (gateNonneg83 s)) rfl
    (checked83 s f) (bound83 s hc)

#print axioms closed83
end T22.Moment.Marked
