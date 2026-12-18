import T22.FaceMarkedConclusion
import T22.FaceMarkedRun17
import T22.RankMarkedProof17
import T22.RefGateProof1
import T22.MomentMarkBound17

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid17 : ∀ j, costs witness17 j = true := by decide +kernel
private theorem sum17 : enough book17 job17 units17 := by unfold enough;decide +kernel

theorem closed17 : Solved task17 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word17 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task17.verified⟩
  have f : Forced Y (graph .r264) word17 := forced_of_check (r:=.r264) hc task17.verified
  have req : Required false Y (graph .r264) word17 := fun h => (Bool.false_ne_true h).elim
  exact conclude book17 job17 bank17 extra17 units17 s hc rows17 paid17 sum17
    costs17 (Two.scanned book17 job17 false s req rows17 (by decide +kernel) Piece.scan17)
    (gate_total job17 rfl rfl s (gateNonneg17 s)) rfl
    (checked17 s f) (bound17 s hc)

#print axioms closed17
end T22.Moment.Marked
