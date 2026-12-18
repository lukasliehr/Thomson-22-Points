import T22.FaceMarkedConclusion
import T22.FaceMarkedRun91
import T22.RankMarkedProof91
import T22.RefGateProof9
import T22.MomentMarkBound91

namespace T22.Moment.Marked
open Endgame Census Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid91 : ∀ j, costs witness91 j = true := by decide +kernel
private theorem sum91 : enough book91 job91 units91 := by unfold enough;decide +kernel

theorem closed91 : Solved task91 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word91 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task91.verified⟩
  have f : Forced Y (graph .r264) word91 := forced_of_check (r:=.r264) hc task91.verified
  have req : Required false Y (graph .r264) word91 := fun h => (Bool.false_ne_true h).elim
  exact conclude book91 job91 bank91 extra91 units91 s hc rows91 paid91 sum91
    costs91 (book91.scanned job91 false s req rows91 Piece.scan91)
    (gate_total job91 rfl rfl s (gateNonneg91 s)) rfl
    (checked91 s f) (bound91 s hc)

#print axioms closed91
end T22.Moment.Marked
