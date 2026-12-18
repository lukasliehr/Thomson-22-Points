import T22.FaceMarkedConclusion
import T22.FaceMarkedRun89
import T22.RankMarkedProof89
import T22.RefGateProof8
import T22.MomentMarkBound89

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid89 : ∀ j, costs witness89 j = true := by decide +kernel
private theorem sum89 : enough book89 job89 units89 := by unfold enough;decide +kernel

theorem closed89 : Solved task89 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word89 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task89.verified⟩
  have f : Forced Y (graph .r262) word89 := forced_of_check (r:=.r262) hc task89.verified
  have req : Required false Y (graph .r262) word89 := fun h => (Bool.false_ne_true h).elim
  exact conclude book89 job89 bank89 extra89 units89 s hc rows89 paid89 sum89
    costs89 (Two.scanned book89 job89 false s req rows89 (by decide +kernel) Piece.scan89)
    (gate_total job89 rfl rfl s (gateNonneg89 s)) rfl
    (checked89 s f) (bound89 s hc)

#print axioms closed89
end T22.Moment.Marked
