import T22.FaceMarkedConclusion
import T22.FaceMarkedRun76
import T22.RankMarkedProof76
import T22.RefGateProof7
import T22.MomentMarkBound76

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid76 : ∀ j, costs witness76 j = true := by decide +kernel
private theorem sum76 : enough book76 job76 units76 := by unfold enough;decide +kernel

theorem closed76 : Solved task76 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word76 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task76.verified⟩
  have f : Forced Y (graph .r12279) word76 := forced_of_check (r:=.r12279) hc task76.verified
  exact conclude book76 job76 bank76 extra76 units76 s hc rows76 paid76 sum76
    costs76 (Band.Tight.scanned book76 job76 allowance76 s rows76 (by decide +kernel) Piece.scan76)
    (gate_total job76 rfl rfl s (gateNonneg76 s)) rfl
    (checked76 s f) (bound76 s hc)

#print axioms closed76
end T22.Moment.Marked
