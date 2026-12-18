import T22.FaceMarkedConclusion
import T22.FaceMarkedRun30
import T22.RankMarkedProof30
import T22.RefGateProof3
import T22.MomentMarkBound30

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid30 : ∀ j, costs witness30 j = true := by decide +kernel
private theorem sum30 : enough book30 job30 units30 := by unfold enough;decide +kernel

theorem closed30 : Solved task30 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word30 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task30.verified⟩
  have f : Forced Y (graph .r12279) word30 := forced_of_check (r:=.r12279) hc task30.verified
  have req : Required false Y (graph .r12279) word30 := fun h => (Bool.false_ne_true h).elim
  exact conclude book30 job30 bank30 extra30 units30 s hc rows30 paid30 sum30
    costs30 (Two.scanned book30 job30 false s req rows30 (by decide +kernel) Piece.scan30)
    (gate_total job30 rfl rfl s (gateNonneg30 s)) rfl
    (checked30 s f) (bound30 s hc)

#print axioms closed30
end T22.Moment.Marked
