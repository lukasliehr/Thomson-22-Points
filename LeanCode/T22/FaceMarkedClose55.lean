import T22.FaceMarkedConclusion
import T22.FaceMarkedRun55
import T22.RankMarkedProof55
import T22.RefGateProof5
import T22.MomentMarkBound55

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid55 : ∀ j, costs witness55 j = true := by decide +kernel
private theorem sum55 : enough book55 job55 units55 := by unfold enough;decide +kernel

theorem closed55 : Solved task55 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word55 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task55.verified⟩
  have f : Forced Y (graph .r264) word55 := forced_of_check (r:=.r264) hc task55.verified
  have req : Required false Y (graph .r264) word55 := fun h => (Bool.false_ne_true h).elim
  exact conclude book55 job55 bank55 extra55 units55 s hc rows55 paid55 sum55
    costs55 (Two.scanned book55 job55 false s req rows55 (by decide +kernel) Piece.scan55)
    (gate_total job55 rfl rfl s (gateNonneg55 s)) rfl
    (checked55 s f) (bound55 s hc)

#print axioms closed55
end T22.Moment.Marked
