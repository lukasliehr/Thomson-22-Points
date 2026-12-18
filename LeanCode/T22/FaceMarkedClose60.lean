import T22.FaceMarkedConclusion
import T22.FaceMarkedRun60
import T22.RankMarkedProof60
import T22.RefGateProof6
import T22.MomentMarkBound60

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid60 : ∀ j, costs witness60 j = true := by decide +kernel
private theorem sum60 : enough book60 job60 units60 := by unfold enough;decide +kernel

theorem closed60 : Solved task60 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word60 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task60.verified⟩
  have f : Forced Y (graph .r264) word60 := forced_of_check (r:=.r264) hc task60.verified
  exact conclude book60 job60 bank60 extra60 units60 s hc rows60 paid60 sum60
    costs60 (Band.Tight.scanned book60 job60 allowance60 s rows60 (by decide +kernel) Piece.scan60)
    (gate_total job60 rfl rfl s (gateNonneg60 s)) rfl
    (checked60 s f) (bound60 s hc)

#print axioms closed60
end T22.Moment.Marked
