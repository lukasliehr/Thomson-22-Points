import T22.FaceMarkedConclusion
import T22.FaceMarkedRun63
import T22.RankMarkedProof63
import T22.RefGateProof6
import T22.MomentMarkBound63

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid63 : ∀ j, costs witness63 j = true := by decide +kernel
private theorem sum63 : enough book63 job63 units63 := by unfold enough;decide +kernel

theorem closed63 : Solved task63 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word63 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task63.verified⟩
  have f : Forced Y (graph .r264) word63 := forced_of_check (r:=.r264) hc task63.verified
  have req : Required false Y (graph .r264) word63 := fun h => (Bool.false_ne_true h).elim
  exact conclude book63 job63 bank63 extra63 units63 s hc rows63 paid63 sum63
    costs63 (Two.scanned book63 job63 false s req rows63 (by decide +kernel) Piece.scan63)
    (gate_total job63 rfl rfl s (gateNonneg63 s)) rfl
    (checked63 s f) (bound63 s hc)

#print axioms closed63
end T22.Moment.Marked
