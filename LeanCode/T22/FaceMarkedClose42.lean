import T22.FaceMarkedConclusion
import T22.FaceMarkedRun42
import T22.RankMarkedProof42
import T22.RefGateProof4
import T22.MomentMarkBound42

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid42 : ∀ j, costs witness42 j = true := by decide +kernel
private theorem sum42 : enough book42 job42 units42 := by unfold enough;decide +kernel

theorem closed42 : Solved task42 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word42 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task42.verified⟩
  have f : Forced Y (graph .r264) word42 := forced_of_check (r:=.r264) hc task42.verified
  have req : Required false Y (graph .r264) word42 := fun h => (Bool.false_ne_true h).elim
  exact conclude book42 job42 bank42 extra42 units42 s hc rows42 paid42 sum42
    costs42 (Two.scanned book42 job42 false s req rows42 (by decide +kernel) Piece.scan42)
    (gate_total job42 rfl rfl s (gateNonneg42 s)) rfl
    (checked42 s f) (bound42 s hc)

#print axioms closed42
end T22.Moment.Marked
