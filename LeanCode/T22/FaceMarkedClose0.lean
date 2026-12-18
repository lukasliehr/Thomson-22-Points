import T22.FaceMarkedConclusion
import T22.FaceMarkedRun0
import T22.RankMarkedProof0
import T22.RefGateProof0
import T22.MomentMarkBound0

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid0 : ∀ j, costs witness0 j = true := by decide +kernel
private theorem sum0 : enough book0 job0 units0 := by unfold enough;decide +kernel

theorem closed0 : Solved task0 := by
  intro Y hy hc
  have s : Setup Y (graph .r455) word0 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task0.verified⟩
  have f : Forced Y (graph .r455) word0 := forced_of_check (r:=.r455) hc task0.verified
  have req : Required false Y (graph .r455) word0 := fun h => (Bool.false_ne_true h).elim
  exact conclude book0 job0 bank0 extra0 units0 s hc rows0 paid0 sum0
    costs0 (Swift.scanned book0 job0 false s req rows0 blank0 Piece.scan0)
    (gate_total job0 rfl rfl s (gateNonneg0 s)) rfl
    (checked0 s f) (bound0 s hc)

#print axioms closed0
end T22.Moment.Marked
