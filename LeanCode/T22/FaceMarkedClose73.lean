import T22.FaceMarkedConclusion
import T22.FaceMarkedRun73
import T22.RankMarkedProof73
import T22.RefGateProof7
import T22.MomentMarkBound73

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid73 : ∀ j, costs witness73 j = true := by decide +kernel
private theorem sum73 : enough book73 job73 units73 := by unfold enough;decide +kernel

theorem closed73 : Solved task73 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word73 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task73.verified⟩
  have f : Forced Y (graph .r12279) word73 := forced_of_check (r:=.r12279) hc task73.verified
  exact conclude book73 job73 bank73 extra73 units73 s hc rows73 paid73 sum73
    costs73 (Band.Tight.scanned book73 job73 allowance73 s rows73 (by decide +kernel) Piece.scan73)
    (gate_total job73 rfl rfl s (gateNonneg73 s)) rfl
    (checked73 s f) (bound73 s hc)

#print axioms closed73
end T22.Moment.Marked
