import T22.FaceMarkedConclusion
import T22.FaceMarkedRun41
import T22.RankMarkedProof41
import T22.RefGateProof4
import T22.MomentMarkBound41

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid41 : ∀ j, costs witness41 j = true := by decide +kernel
private theorem sum41 : enough book41 job41 units41 := by unfold enough;decide +kernel

theorem closed41 : Solved task41 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word41 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task41.verified⟩
  have f : Forced Y (graph .r264) word41 := forced_of_check (r:=.r264) hc task41.verified
  have req : Required false Y (graph .r264) word41 := fun h => (Bool.false_ne_true h).elim
  exact conclude book41 job41 bank41 extra41 units41 s hc rows41 paid41 sum41
    costs41 (Swift.scanned book41 job41 false s req rows41 blank41 Piece.scan41)
    (gate_total job41 rfl rfl s (gateNonneg41 s)) rfl
    (checked41 s f) (bound41 s hc)

#print axioms closed41
end T22.Moment.Marked
