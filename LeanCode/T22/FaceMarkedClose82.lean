import T22.FaceMarkedConclusion
import T22.FaceMarkedRun82
import T22.RankMarkedProof82
import T22.RefGateProof8
import T22.MomentMarkBound82

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid82 : ∀ j, costs witness82 j = true := by decide +kernel
private theorem sum82 : enough book82 job82 units82 := by unfold enough;decide +kernel

theorem closed82 : Solved task82 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word82 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task82.verified⟩
  have f : Forced Y (graph .r12279) word82 := forced_of_check (r:=.r12279) hc task82.verified
  have req : Required false Y (graph .r12279) word82 := fun h => (Bool.false_ne_true h).elim
  exact conclude book82 job82 bank82 extra82 units82 s hc rows82 paid82 sum82
    costs82 (Two.scanned book82 job82 false s req rows82 (by decide +kernel) Piece.scan82)
    (gate_total job82 rfl rfl s (gateNonneg82 s)) rfl
    (checked82 s f) (bound82 s hc)

#print axioms closed82
end T22.Moment.Marked
