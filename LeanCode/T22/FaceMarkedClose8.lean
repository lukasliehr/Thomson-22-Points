import T22.FaceMarkedConclusion
import T22.FaceMarkedRun8
import T22.RankMarkedProof8
import T22.RefGateProof0
import T22.MomentMarkBound8

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid8 : ∀ j, costs witness8 j = true := by decide +kernel
private theorem sum8 : enough book8 job8 units8 := by unfold enough;decide +kernel

theorem closed8 : Solved task8 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word8 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task8.verified⟩
  have f : Forced Y (graph .r262) word8 := forced_of_check (r:=.r262) hc task8.verified
  have req : Required false Y (graph .r262) word8 := fun h => (Bool.false_ne_true h).elim
  exact conclude book8 job8 bank8 extra8 units8 s hc rows8 paid8 sum8
    costs8 (Two.scanned book8 job8 false s req rows8 (by decide +kernel) Piece.scan8)
    (gate_total job8 rfl rfl s (gateNonneg8 s)) rfl
    (checked8 s f) (bound8 s hc)

#print axioms closed8
end T22.Moment.Marked
