import T22.FaceMarkedConclusion
import T22.FaceMarkedRun15
import T22.RankMarkedProof15
import T22.RefGateProof1
import T22.MomentMarkBound15

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid15 : ∀ j, costs witness15 j = true := by decide +kernel
private theorem sum15 : enough book15 job15 units15 := by unfold enough;decide +kernel

theorem closed15 : Solved task15 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word15 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task15.verified⟩
  have f : Forced Y (graph .r264) word15 := forced_of_check (r:=.r264) hc task15.verified
  have req : Required false Y (graph .r264) word15 := fun h => (Bool.false_ne_true h).elim
  exact conclude book15 job15 bank15 extra15 units15 s hc rows15 paid15 sum15
    costs15 (Two.scanned book15 job15 false s req rows15 (by decide +kernel) Piece.scan15)
    (gate_total job15 rfl rfl s (gateNonneg15 s)) rfl
    (checked15 s f) (bound15 s hc)

#print axioms closed15
end T22.Moment.Marked
