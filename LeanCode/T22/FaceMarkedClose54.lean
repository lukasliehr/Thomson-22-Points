import T22.FaceMarkedConclusion
import T22.FaceMarkedRun54
import T22.RankMarkedProof54
import T22.RefGateProof5
import T22.MomentMarkBound54

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid54 : ∀ j, costs witness54 j = true := by decide +kernel
private theorem sum54 : enough book54 job54 units54 := by unfold enough;decide +kernel

theorem closed54 : Solved task54 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word54 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task54.verified⟩
  have f : Forced Y (graph .r264) word54 := forced_of_check (r:=.r264) hc task54.verified
  have req : Required false Y (graph .r264) word54 := fun h => (Bool.false_ne_true h).elim
  exact conclude book54 job54 bank54 extra54 units54 s hc rows54 paid54 sum54
    costs54 (Two.scanned book54 job54 false s req rows54 (by decide +kernel) Piece.scan54)
    (gate_total job54 rfl rfl s (gateNonneg54 s)) rfl
    (checked54 s f) (bound54 s hc)

#print axioms closed54
end T22.Moment.Marked
