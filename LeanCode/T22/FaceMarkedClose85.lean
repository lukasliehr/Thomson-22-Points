import T22.FaceMarkedConclusion
import T22.FaceMarkedRun85
import T22.RankMarkedProof85
import T22.RefGateProof8
import T22.MomentMarkBound85

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid85 : ∀ j, costs witness85 j = true := by decide +kernel
private theorem sum85 : enough book85 job85 units85 := by unfold enough;decide +kernel

theorem closed85 : Solved task85 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word85 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task85.verified⟩
  have f : Forced Y (graph .r12279) word85 := forced_of_check (r:=.r12279) hc task85.verified
  exact conclude book85 job85 bank85 extra85 units85 s hc rows85 paid85 sum85
    costs85 (Band.Tight.scanned book85 job85 allowance85 s rows85 (by decide +kernel) Piece.scan85)
    (gate_total job85 rfl rfl s (gateNonneg85 s)) rfl
    (checked85 s f) (bound85 s hc)

#print axioms closed85
end T22.Moment.Marked
