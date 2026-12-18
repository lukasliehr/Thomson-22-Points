import T22.FaceMarkedConclusion
import T22.FaceMarkedRun40
import T22.RankMarkedProof40
import T22.RefGateProof4
import T22.MomentMarkBound40

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid40 : ∀ j, costs witness40 j = true := by decide +kernel
private theorem sum40 : enough book40 job40 units40 := by unfold enough;decide +kernel

theorem closed40 : Solved task40 := by
  intro Y hy hc
  have s : Setup Y (graph .r455) word40 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task40.verified⟩
  have f : Forced Y (graph .r455) word40 := forced_of_check (r:=.r455) hc task40.verified
  have req : Required false Y (graph .r455) word40 := fun h => (Bool.false_ne_true h).elim
  exact conclude book40 job40 bank40 extra40 units40 s hc rows40 paid40 sum40
    costs40 (Two.scanned book40 job40 false s req rows40 (by decide +kernel) Piece.scan40)
    (gate_total job40 rfl rfl s (gateNonneg40 s)) rfl
    (checked40 s f) (bound40 s hc)

#print axioms closed40
end T22.Moment.Marked
