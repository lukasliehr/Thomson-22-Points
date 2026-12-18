import T22.FaceMarkedConclusion
import T22.FaceMarkedRun90
import T22.RankMarkedProof90
import T22.RefGateProof9
import T22.MomentMarkBound90

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid90 : ∀ j, costs witness90 j = true := by decide +kernel
private theorem sum90 : enough book90 job90 units90 := by unfold enough;decide +kernel

theorem closed90 : Solved task90 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word90 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task90.verified⟩
  have f : Forced Y (graph .r262) word90 := forced_of_check (r:=.r262) hc task90.verified
  have req : Required false Y (graph .r262) word90 := fun h => (Bool.false_ne_true h).elim
  exact conclude book90 job90 bank90 extra90 units90 s hc rows90 paid90 sum90
    costs90 (Two.scanned book90 job90 false s req rows90 (by decide +kernel) Piece.scan90)
    (gate_total job90 rfl rfl s (gateNonneg90 s)) rfl
    (checked90 s f) (bound90 s hc)

#print axioms closed90
end T22.Moment.Marked
