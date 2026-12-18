import T22.FaceMarkedConclusion
import T22.FaceMarkedRun99
import T22.RankMarkedProof99
import T22.RefGateProof9
import T22.MomentMarkBound99

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid99 : ∀ j, costs witness99 j = true := by decide +kernel
private theorem sum99 : enough book99 job99 units99 := by unfold enough;decide +kernel

theorem closed99 : Solved task99 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word99 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task99.verified⟩
  have f : Forced Y (graph .r264) word99 := forced_of_check (r:=.r264) hc task99.verified
  exact conclude book99 job99 bank99 extra99 units99 s hc rows99 paid99 sum99
    costs99 (Band.Tight.scanned book99 job99 allowance99 s rows99 (by decide +kernel) Piece.scan99)
    (gate_total job99 rfl rfl s (gateNonneg99 s)) rfl
    (checked99 s f) (bound99 s hc)

#print axioms closed99
end T22.Moment.Marked
