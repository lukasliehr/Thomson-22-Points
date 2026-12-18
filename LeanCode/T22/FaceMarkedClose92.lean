import T22.FaceMarkedConclusion
import T22.FaceMarkedRun92
import T22.RankMarkedProof92
import T22.RefGateProof9
import T22.MomentMarkBound92

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid92 : ∀ j, costs witness92 j = true := by decide +kernel
private theorem sum92 : enough book92 job92 units92 := by unfold enough;decide +kernel

theorem closed92 : Solved task92 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word92 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task92.verified⟩
  have f : Forced Y (graph .r264) word92 := forced_of_check (r:=.r264) hc task92.verified
  have req : Required false Y (graph .r264) word92 := fun h => (Bool.false_ne_true h).elim
  exact conclude book92 job92 bank92 extra92 units92 s hc rows92 paid92 sum92
    costs92 (Two.scanned book92 job92 false s req rows92 (by decide +kernel) Piece.scan92)
    (gate_total job92 rfl rfl s (gateNonneg92 s)) rfl
    (checked92 s f) (bound92 s hc)

#print axioms closed92
end T22.Moment.Marked
