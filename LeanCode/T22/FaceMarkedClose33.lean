import T22.FaceMarkedConclusion
import T22.FaceMarkedRun33
import T22.RankMarkedProof33
import T22.RefGateProof3
import T22.MomentMarkBound33

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid33 : ∀ j, costs witness33 j = true := by decide +kernel
private theorem sum33 : enough book33 job33 units33 := by unfold enough;decide +kernel

theorem closed33 : Solved task33 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word33 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task33.verified⟩
  have f : Forced Y (graph .r262) word33 := forced_of_check (r:=.r262) hc task33.verified
  have req : Required false Y (graph .r262) word33 := fun h => (Bool.false_ne_true h).elim
  exact conclude book33 job33 bank33 extra33 units33 s hc rows33 paid33 sum33
    costs33 (Two.scanned book33 job33 false s req rows33 (by decide +kernel) Piece.scan33)
    (gate_total job33 rfl rfl s (gateNonneg33 s)) rfl
    (checked33 s f) (bound33 s hc)

#print axioms closed33
end T22.Moment.Marked
