import T22.FaceMarkedConclusion
import T22.FaceMarkedRun44
import T22.RankMarkedProof44
import T22.RefGateProof4
import T22.MomentMarkBound44

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid44 : ∀ j, costs witness44 j = true := by decide +kernel
private theorem sum44 : enough book44 job44 units44 := by unfold enough;decide +kernel

theorem closed44 : Solved task44 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word44 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task44.verified⟩
  have f : Forced Y (graph .r264) word44 := forced_of_check (r:=.r264) hc task44.verified
  have req : Required false Y (graph .r264) word44 := fun h => (Bool.false_ne_true h).elim
  exact conclude book44 job44 bank44 extra44 units44 s hc rows44 paid44 sum44
    costs44 (Two.scanned book44 job44 false s req rows44 (by decide +kernel) Piece.scan44)
    (gate_total job44 rfl rfl s (gateNonneg44 s)) rfl
    (checked44 s f) (bound44 s hc)

#print axioms closed44
end T22.Moment.Marked
