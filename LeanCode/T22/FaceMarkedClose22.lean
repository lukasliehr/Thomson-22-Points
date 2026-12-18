import T22.FaceMarkedConclusion
import T22.FaceMarkedRun22
import T22.RankMarkedProof22
import T22.RefGateProof2
import T22.MomentMarkBound22

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid22 : ∀ j, costs witness22 j = true := by decide +kernel
private theorem sum22 : enough book22 job22 units22 := by unfold enough;decide +kernel

theorem closed22 : Solved task22 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word22 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task22.verified⟩
  have f : Forced Y (graph .r264) word22 := forced_of_check (r:=.r264) hc task22.verified
  have req : Required false Y (graph .r264) word22 := fun h => (Bool.false_ne_true h).elim
  exact conclude book22 job22 bank22 extra22 units22 s hc rows22 paid22 sum22
    costs22 (Two.scanned book22 job22 false s req rows22 (by decide +kernel) Piece.scan22)
    (gate_total job22 rfl rfl s (gateNonneg22 s)) rfl
    (checked22 s f) (bound22 s hc)

#print axioms closed22
end T22.Moment.Marked
