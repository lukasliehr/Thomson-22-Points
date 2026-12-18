import T22.FaceMarkedConclusion
import T22.FaceMarkedRun97
import T22.RankMarkedProof97
import T22.RefGateProof9
import T22.MomentMarkBound97

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid97 : ∀ j, costs witness97 j = true := by decide +kernel
private theorem sum97 : enough book97 job97 units97 := by unfold enough;decide +kernel

theorem closed97 : Solved task97 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word97 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task97.verified⟩
  have f : Forced Y (graph .r264) word97 := forced_of_check (r:=.r264) hc task97.verified
  exact conclude book97 job97 bank97 extra97 units97 s hc rows97 paid97 sum97
    costs97 (Band.Tight.scanned book97 job97 allowance97 s rows97 (by decide +kernel) Piece.scan97)
    (gate_total job97 rfl rfl s (gateNonneg97 s)) rfl
    (checked97 s f) (bound97 s hc)

#print axioms closed97
end T22.Moment.Marked
