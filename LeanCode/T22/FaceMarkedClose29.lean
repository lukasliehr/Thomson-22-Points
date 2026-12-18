import T22.FaceMarkedConclusion
import T22.FaceMarkedRun29
import T22.RankMarkedProof29
import T22.RefGateProof2
import T22.MomentMarkBound29

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid29 : ∀ j, costs witness29 j = true := by decide +kernel
private theorem sum29 : enough book29 job29 units29 := by unfold enough;decide +kernel

theorem closed29 : Solved task29 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word29 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task29.verified⟩
  have f : Forced Y (graph .r12279) word29 := forced_of_check (r:=.r12279) hc task29.verified
  have req : Required false Y (graph .r12279) word29 := fun h => (Bool.false_ne_true h).elim
  exact conclude book29 job29 bank29 extra29 units29 s hc rows29 paid29 sum29
    costs29 (Two.scanned book29 job29 false s req rows29 (by decide +kernel) Piece.scan29)
    (gate_total job29 rfl rfl s (gateNonneg29 s)) rfl
    (checked29 s f) (bound29 s hc)

#print axioms closed29
end T22.Moment.Marked
