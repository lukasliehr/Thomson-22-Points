import T22.FaceMarkedConclusion
import T22.FaceMarkedRun77
import T22.RankMarkedProof77
import T22.RefGateProof7
import T22.MomentMarkBound77

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid77 : ∀ j, costs witness77 j = true := by decide +kernel
private theorem sum77 : enough book77 job77 units77 := by unfold enough;decide +kernel

theorem closed77 : Solved task77 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word77 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task77.verified⟩
  have f : Forced Y (graph .r12279) word77 := forced_of_check (r:=.r12279) hc task77.verified
  exact conclude book77 job77 bank77 extra77 units77 s hc rows77 paid77 sum77
    costs77 (Band.Tight.scanned book77 job77 allowance77 s rows77 (by decide +kernel) Piece.scan77)
    (gate_total job77 rfl rfl s (gateNonneg77 s)) rfl
    (checked77 s f) (bound77 s hc)

#print axioms closed77
end T22.Moment.Marked
