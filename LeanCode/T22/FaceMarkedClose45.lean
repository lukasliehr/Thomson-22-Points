import T22.FaceMarkedConclusion
import T22.FaceMarkedRun45
import T22.RankMarkedProof45
import T22.RefGateProof4
import T22.MomentMarkBound45

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid45 : ∀ j, costs witness45 j = true := by decide +kernel
private theorem sum45 : enough book45 job45 units45 := by unfold enough;decide +kernel

theorem closed45 : Solved task45 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word45 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task45.verified⟩
  have f : Forced Y (graph .r264) word45 := forced_of_check (r:=.r264) hc task45.verified
  have req : Required false Y (graph .r264) word45 := fun h => (Bool.false_ne_true h).elim
  exact conclude book45 job45 bank45 extra45 units45 s hc rows45 paid45 sum45
    costs45 (Two.scanned book45 job45 false s req rows45 (by decide +kernel) Piece.scan45)
    (gate_total job45 rfl rfl s (gateNonneg45 s)) rfl
    (checked45 s f) (bound45 s hc)

#print axioms closed45
end T22.Moment.Marked
