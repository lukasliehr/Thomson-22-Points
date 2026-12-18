import T22.FaceMarkedConclusion
import T22.FaceMarkedRun59
import T22.RankMarkedProof59
import T22.RefGateProof5
import T22.MomentMarkBound59

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid59 : ∀ j, costs witness59 j = true := by decide +kernel
private theorem sum59 : enough book59 job59 units59 := by unfold enough;decide +kernel

theorem closed59 : Solved task59 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word59 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task59.verified⟩
  have f : Forced Y (graph .r264) word59 := forced_of_check (r:=.r264) hc task59.verified
  exact conclude book59 job59 bank59 extra59 units59 s hc rows59 paid59 sum59
    costs59 (Band.Tight.scanned book59 job59 allowance59 s rows59 (by decide +kernel) Piece.scan59)
    (gate_total job59 rfl rfl s (gateNonneg59 s)) rfl
    (checked59 s f) (bound59 s hc)

#print axioms closed59
end T22.Moment.Marked
