import T22.FaceMarkedConclusion
import T22.FaceMarkedRun2
import T22.RankMarkedProof2
import T22.RefGateProof0
import T22.MomentMarkBound2

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid2 : ∀ j, costs witness2 j = true := by decide +kernel
private theorem sum2 : enough book2 job2 units2 := by unfold enough;decide +kernel

theorem closed2 : Solved task2 := by
  intro Y hy hc
  have s : Setup Y (graph .r12272) word2 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task2.verified⟩
  have f : Forced Y (graph .r12272) word2 := forced_of_check (r:=.r12272) hc task2.verified
  exact conclude book2 job2 bank2 extra2 units2 s hc rows2 paid2 sum2
    costs2 (Band.Tight.scanned book2 job2 allowance2 s rows2 (by decide +kernel) Piece.scan2)
    (gate_total job2 rfl rfl s (gateNonneg2 s)) rfl
    (checked2 s f) (bound2 s hc)

#print axioms closed2
end T22.Moment.Marked
