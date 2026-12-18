import T22.FaceMarkedConclusion
import T22.FaceMarkedRun13
import T22.RankMarkedProof13
import T22.RefGateProof1
import T22.MomentMarkBound13

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid13 : ∀ j, costs witness13 j = true := by decide +kernel
private theorem sum13 : enough book13 job13 units13 := by unfold enough;decide +kernel

theorem closed13 : Solved task13 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word13 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task13.verified⟩
  have f : Forced Y (graph .r262) word13 := forced_of_check (r:=.r262) hc task13.verified
  have req : Required false Y (graph .r262) word13 := fun h => (Bool.false_ne_true h).elim
  exact conclude book13 job13 bank13 extra13 units13 s hc rows13 paid13 sum13
    costs13 (Two.scanned book13 job13 false s req rows13 (by decide +kernel) Piece.scan13)
    (gate_total job13 rfl rfl s (gateNonneg13 s)) rfl
    (checked13 s f) (bound13 s hc)

#print axioms closed13
end T22.Moment.Marked
