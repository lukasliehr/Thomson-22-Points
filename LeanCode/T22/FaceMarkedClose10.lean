import T22.FaceMarkedConclusion
import T22.FaceMarkedRun10
import T22.RankMarkedProof10
import T22.RefGateProof1
import T22.MomentMarkBound10

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid10 : ∀ j, costs witness10 j = true := by decide +kernel
private theorem sum10 : enough book10 job10 units10 := by unfold enough;decide +kernel

theorem closed10 : Solved task10 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word10 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task10.verified⟩
  have f : Forced Y (graph .r262) word10 := forced_of_check (r:=.r262) hc task10.verified
  have req : Required false Y (graph .r262) word10 := fun h => (Bool.false_ne_true h).elim
  exact conclude book10 job10 bank10 extra10 units10 s hc rows10 paid10 sum10
    costs10 (Two.scanned book10 job10 false s req rows10 (by decide +kernel) Piece.scan10)
    (gate_total job10 rfl rfl s (gateNonneg10 s)) rfl
    (checked10 s f) (bound10 s hc)

#print axioms closed10
end T22.Moment.Marked
