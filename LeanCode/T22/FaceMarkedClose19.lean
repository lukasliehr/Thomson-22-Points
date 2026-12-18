import T22.FaceMarkedConclusion
import T22.FaceMarkedRun19
import T22.RankMarkedProof19
import T22.RefGateProof1
import T22.MomentMarkBound19

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid19 : ∀ j, costs witness19 j = true := by decide +kernel
private theorem sum19 : enough book19 job19 units19 := by unfold enough;decide +kernel

theorem closed19 : Solved task19 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word19 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task19.verified⟩
  have f : Forced Y (graph .r264) word19 := forced_of_check (r:=.r264) hc task19.verified
  have req : Required false Y (graph .r264) word19 := fun h => (Bool.false_ne_true h).elim
  exact conclude book19 job19 bank19 extra19 units19 s hc rows19 paid19 sum19
    costs19 (Two.scanned book19 job19 false s req rows19 (by decide +kernel) Piece.scan19)
    (gate_total job19 rfl rfl s (gateNonneg19 s)) rfl
    (checked19 s f) (bound19 s hc)

#print axioms closed19
end T22.Moment.Marked
