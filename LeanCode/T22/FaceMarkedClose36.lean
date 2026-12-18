import T22.FaceMarkedConclusion
import T22.FaceMarkedRun36
import T22.RankMarkedProof36
import T22.RefGateProof3
import T22.MomentMarkBound36

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid36 : ∀ j, costs witness36 j = true := by decide +kernel
private theorem sum36 : enough book36 job36 units36 := by unfold enough;decide +kernel

theorem closed36 : Solved task36 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word36 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task36.verified⟩
  have f : Forced Y (graph .r264) word36 := forced_of_check (r:=.r264) hc task36.verified
  have req : Required false Y (graph .r264) word36 := fun h => (Bool.false_ne_true h).elim
  exact conclude book36 job36 bank36 extra36 units36 s hc rows36 paid36 sum36
    costs36 (Two.scanned book36 job36 false s req rows36 (by decide +kernel) Piece.scan36)
    (gate_total job36 rfl rfl s (gateNonneg36 s)) rfl
    (checked36 s f) (bound36 s hc)

#print axioms closed36
end T22.Moment.Marked
