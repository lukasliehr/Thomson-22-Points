import T22.FaceMarkedConclusion
import T22.FaceMarkedRun65
import T22.RankMarkedProof65
import T22.RefGateProof6
import T22.MomentMarkBound65

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid65 : ∀ j, costs witness65 j = true := by decide +kernel
private theorem sum65 : enough book65 job65 units65 := by unfold enough;decide +kernel

theorem closed65 : Solved task65 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word65 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task65.verified⟩
  have f : Forced Y (graph .r264) word65 := forced_of_check (r:=.r264) hc task65.verified
  exact conclude book65 job65 bank65 extra65 units65 s hc rows65 paid65 sum65
    costs65 (Band.Tight.scanned book65 job65 allowance65 s rows65 (by decide +kernel) Piece.scan65)
    (gate_total job65 rfl rfl s (gateNonneg65 s)) rfl
    (checked65 s f) (bound65 s hc)

#print axioms closed65
end T22.Moment.Marked
