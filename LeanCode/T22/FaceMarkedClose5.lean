import T22.FaceMarkedConclusion
import T22.FaceMarkedRun5
import T22.RankMarkedProof5
import T22.RefGateProof0
import T22.MomentMarkBound5

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid5 : ∀ j, costs witness5 j = true := by decide +kernel
private theorem sum5 : enough book5 job5 units5 := by unfold enough;decide +kernel

theorem closed5 : Solved task5 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word5 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task5.verified⟩
  have f : Forced Y (graph .r12279) word5 := forced_of_check (r:=.r12279) hc task5.verified
  have req : Required false Y (graph .r12279) word5 := fun h => (Bool.false_ne_true h).elim
  exact conclude book5 job5 bank5 extra5 units5 s hc rows5 paid5 sum5
    costs5 (Two.scanned book5 job5 false s req rows5 (by decide +kernel) Piece.scan5)
    (gate_total job5 rfl rfl s (gateNonneg5 s)) rfl
    (checked5 s f) (bound5 s hc)

#print axioms closed5
end T22.Moment.Marked
