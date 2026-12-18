import T22.FaceMarkedConclusion
import T22.FaceMarkedRun37
import T22.RankMarkedProof37
import T22.RefGateProof3
import T22.MomentMarkBound37

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid37 : ∀ j, costs witness37 j = true := by decide +kernel
private theorem sum37 : enough book37 job37 units37 := by unfold enough;decide +kernel

theorem closed37 : Solved task37 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word37 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task37.verified⟩
  have f : Forced Y (graph .r264) word37 := forced_of_check (r:=.r264) hc task37.verified
  have req : Required false Y (graph .r264) word37 := fun h => (Bool.false_ne_true h).elim
  exact conclude book37 job37 bank37 extra37 units37 s hc rows37 paid37 sum37
    costs37 (Two.scanned book37 job37 false s req rows37 (by decide +kernel) Piece.scan37)
    (gate_total job37 rfl rfl s (gateNonneg37 s)) rfl
    (checked37 s f) (bound37 s hc)

#print axioms closed37
end T22.Moment.Marked
