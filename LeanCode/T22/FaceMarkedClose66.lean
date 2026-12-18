import T22.FaceMarkedConclusion
import T22.FaceMarkedRun66
import T22.RankMarkedProof66
import T22.RefGateProof6
import T22.MomentMarkBound66

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid66 : ∀ j, costs witness66 j = true := by decide +kernel
private theorem sum66 : enough book66 job66 units66 := by unfold enough;decide +kernel

theorem closed66 : Solved task66 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word66 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task66.verified⟩
  have f : Forced Y (graph .r264) word66 := forced_of_check (r:=.r264) hc task66.verified
  exact conclude book66 job66 bank66 extra66 units66 s hc rows66 paid66 sum66
    costs66 (Band.Tight.scanned book66 job66 allowance66 s rows66 (by decide +kernel) Piece.scan66)
    (gate_total job66 rfl rfl s (gateNonneg66 s)) rfl
    (checked66 s f) (bound66 s hc)

#print axioms closed66
end T22.Moment.Marked
