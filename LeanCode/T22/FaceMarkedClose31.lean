import T22.FaceMarkedConclusion
import T22.FaceMarkedRun31
import T22.RankMarkedProof31
import T22.RefGateProof3
import T22.MomentMarkBound31

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid31 : ∀ j, costs witness31 j = true := by decide +kernel
private theorem sum31 : enough book31 job31 units31 := by unfold enough;decide +kernel

theorem closed31 : Solved task31 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word31 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task31.verified⟩
  have f : Forced Y (graph .r12279) word31 := forced_of_check (r:=.r12279) hc task31.verified
  have req : Required false Y (graph .r12279) word31 := fun h => (Bool.false_ne_true h).elim
  exact conclude book31 job31 bank31 extra31 units31 s hc rows31 paid31 sum31
    costs31 (Swift.scanned book31 job31 false s req rows31 (by decide +kernel) Piece.scan31)
    (gate_total job31 rfl rfl s (gateNonneg31 s)) rfl
    (checked31 s f) (bound31 s hc)

#print axioms closed31
end T22.Moment.Marked
