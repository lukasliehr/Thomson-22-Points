import T22.FaceMarkedConclusion
import T22.FaceMarkedRun104
import T22.RankMarkedProof104
import T22.RefGateProof10
import T22.MomentMarkBound104

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid104 : ∀ j, costs witness104 j = true := by decide +kernel
private theorem sum104 : enough book104 job104 units104 := by unfold enough;decide +kernel

theorem closed104 : Solved task104 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word104 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task104.verified⟩
  have f : Forced Y (graph .r264) word104 := forced_of_check (r:=.r264) hc task104.verified
  exact conclude book104 job104 bank104 extra104 units104 s hc rows104 paid104 sum104
    costs104 (Band.Tight.scanned book104 job104 allowance104 s rows104 (by decide +kernel) Piece.scan104)
    (gate_total job104 rfl rfl s (gateNonneg104 s)) rfl
    (checked104 s f) (bound104 s hc)

#print axioms closed104
end T22.Moment.Marked
