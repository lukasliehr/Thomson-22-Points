import T22.FaceMarkedConclusion
import T22.FaceMarkedRun62
import T22.RankMarkedProof62
import T22.RefGateProof6
import T22.MomentMarkBound62

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid62 : ∀ j, costs witness62 j = true := by decide +kernel
private theorem sum62 : enough book62 job62 units62 := by unfold enough;decide +kernel

theorem closed62 : Solved task62 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word62 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task62.verified⟩
  have f : Forced Y (graph .r264) word62 := forced_of_check (r:=.r264) hc task62.verified
  have req : Required false Y (graph .r264) word62 := fun h => (Bool.false_ne_true h).elim
  exact conclude book62 job62 bank62 extra62 units62 s hc rows62 paid62 sum62
    costs62 (Two.scanned book62 job62 false s req rows62 (by decide +kernel) Piece.scan62)
    (gate_total job62 rfl rfl s (gateNonneg62 s)) rfl
    (checked62 s f) (bound62 s hc)

#print axioms closed62
end T22.Moment.Marked
