import T22.FaceMarkedConclusion
import T22.FaceMarkedRun81
import T22.RankMarkedProof81
import T22.RefGateProof8
import T22.MomentMarkBound81

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid81 : ∀ j, costs witness81 j = true := by decide +kernel
private theorem sum81 : enough book81 job81 units81 := by unfold enough;decide +kernel

theorem closed81 : Solved task81 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word81 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task81.verified⟩
  have f : Forced Y (graph .r12279) word81 := forced_of_check (r:=.r12279) hc task81.verified
  have req : Required false Y (graph .r12279) word81 := fun h => (Bool.false_ne_true h).elim
  exact conclude book81 job81 bank81 extra81 units81 s hc rows81 paid81 sum81
    costs81 (Two.scanned book81 job81 false s req rows81 (by decide +kernel) Piece.scan81)
    (gate_total job81 rfl rfl s (gateNonneg81 s)) rfl
    (checked81 s f) (bound81 s hc)

#print axioms closed81
end T22.Moment.Marked
