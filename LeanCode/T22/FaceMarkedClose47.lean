import T22.FaceMarkedConclusion
import T22.FaceMarkedRun47
import T22.RankMarkedProof47
import T22.RefGateProof4
import T22.MomentMarkBound47

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid47 : ∀ j, costs witness47 j = true := by decide +kernel
private theorem sum47 : enough book47 job47 units47 := by unfold enough;decide +kernel

theorem closed47 : Solved task47 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word47 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task47.verified⟩
  have f : Forced Y (graph .r264) word47 := forced_of_check (r:=.r264) hc task47.verified
  have req : Required false Y (graph .r264) word47 := fun h => (Bool.false_ne_true h).elim
  exact conclude book47 job47 bank47 extra47 units47 s hc rows47 paid47 sum47
    costs47 (Two.scanned book47 job47 false s req rows47 (by decide +kernel) Piece.scan47)
    (gate_total job47 rfl rfl s (gateNonneg47 s)) rfl
    (checked47 s f) (bound47 s hc)

#print axioms closed47
end T22.Moment.Marked
