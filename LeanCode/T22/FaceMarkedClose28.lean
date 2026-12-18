import T22.FaceMarkedConclusion
import T22.FaceMarkedRun28
import T22.RankMarkedProof28
import T22.RefGateProof2
import T22.MomentMarkBound28

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid28 : ∀ j, costs witness28 j = true := by decide +kernel
private theorem sum28 : enough book28 job28 units28 := by unfold enough;decide +kernel

theorem closed28 : Solved task28 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word28 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task28.verified⟩
  have f : Forced Y (graph .r12279) word28 := forced_of_check (r:=.r12279) hc task28.verified
  have req : Required false Y (graph .r12279) word28 := fun h => (Bool.false_ne_true h).elim
  exact conclude book28 job28 bank28 extra28 units28 s hc rows28 paid28 sum28
    costs28 (Two.scanned book28 job28 false s req rows28 (by decide +kernel) Piece.scan28)
    (gate_total job28 rfl rfl s (gateNonneg28 s)) rfl
    (checked28 s f) (bound28 s hc)

#print axioms closed28
end T22.Moment.Marked
