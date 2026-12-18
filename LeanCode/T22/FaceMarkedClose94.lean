import T22.FaceMarkedConclusion
import T22.FaceMarkedRun94
import T22.RankMarkedProof94
import T22.RefGateProof9
import T22.MomentMarkBound94

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid94 : ∀ j, costs witness94 j = true := by decide +kernel
private theorem sum94 : enough book94 job94 units94 := by unfold enough;decide +kernel

theorem closed94 : Solved task94 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word94 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task94.verified⟩
  have f : Forced Y (graph .r12279) word94 := forced_of_check (r:=.r12279) hc task94.verified
  have req : Required false Y (graph .r12279) word94 := fun h => (Bool.false_ne_true h).elim
  exact conclude book94 job94 bank94 extra94 units94 s hc rows94 paid94 sum94
    costs94 (Two.scanned book94 job94 false s req rows94 (by decide +kernel) Piece.scan94)
    (gate_total job94 rfl rfl s (gateNonneg94 s)) rfl
    (checked94 s f) (bound94 s hc)

#print axioms closed94
end T22.Moment.Marked
