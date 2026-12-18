import T22.FaceMarkedConclusion
import T22.FaceMarkedRun39
import T22.RankMarkedProof39
import T22.RefGateProof3
import T22.MomentMarkBound39

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid39 : ∀ j, costs witness39 j = true := by decide +kernel
private theorem sum39 : enough book39 job39 units39 := by unfold enough;decide +kernel

theorem closed39 : Solved task39 := by
  intro Y hy hc
  have s : Setup Y (graph .r455) word39 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task39.verified⟩
  have f : Forced Y (graph .r455) word39 := forced_of_check (r:=.r455) hc task39.verified
  have req : Required false Y (graph .r455) word39 := fun h => (Bool.false_ne_true h).elim
  exact conclude book39 job39 bank39 extra39 units39 s hc rows39 paid39 sum39
    costs39 (Two.scanned book39 job39 false s req rows39 (by decide +kernel) Piece.scan39)
    (gate_total job39 rfl rfl s (gateNonneg39 s)) rfl
    (checked39 s f) (bound39 s hc)

#print axioms closed39
end T22.Moment.Marked
