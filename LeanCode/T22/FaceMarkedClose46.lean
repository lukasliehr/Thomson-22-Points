import T22.FaceMarkedConclusion
import T22.FaceMarkedRun46
import T22.RankMarkedProof46
import T22.RefGateProof4
import T22.MomentMarkBound46

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid46 : ∀ j, costs witness46 j = true := by decide +kernel
private theorem sum46 : enough book46 job46 units46 := by unfold enough;decide +kernel

theorem closed46 : Solved task46 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word46 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task46.verified⟩
  have f : Forced Y (graph .r264) word46 := forced_of_check (r:=.r264) hc task46.verified
  have req : Required false Y (graph .r264) word46 := fun h => (Bool.false_ne_true h).elim
  exact conclude book46 job46 bank46 extra46 units46 s hc rows46 paid46 sum46
    costs46 (Two.scanned book46 job46 false s req rows46 (by decide +kernel) Piece.scan46)
    (gate_total job46 rfl rfl s (gateNonneg46 s)) rfl
    (checked46 s f) (bound46 s hc)

#print axioms closed46
end T22.Moment.Marked
