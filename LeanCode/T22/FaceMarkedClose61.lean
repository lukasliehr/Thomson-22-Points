import T22.FaceMarkedConclusion
import T22.FaceMarkedRun61
import T22.RankMarkedProof61
import T22.RefGateProof6
import T22.MomentMarkBound61

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid61 : ∀ j, costs witness61 j = true := by decide +kernel
private theorem sum61 : enough book61 job61 units61 := by unfold enough;decide +kernel

theorem closed61 : Solved task61 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word61 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task61.verified⟩
  have f : Forced Y (graph .r264) word61 := forced_of_check (r:=.r264) hc task61.verified
  have req : Required false Y (graph .r264) word61 := fun h => (Bool.false_ne_true h).elim
  exact conclude book61 job61 bank61 extra61 units61 s hc rows61 paid61 sum61
    costs61 (Two.scanned book61 job61 false s req rows61 (by decide +kernel) Piece.scan61)
    (gate_total job61 rfl rfl s (gateNonneg61 s)) rfl
    (checked61 s f) (bound61 s hc)

#print axioms closed61
end T22.Moment.Marked
