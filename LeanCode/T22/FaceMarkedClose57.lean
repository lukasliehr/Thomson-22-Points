import T22.FaceMarkedConclusion
import T22.FaceMarkedRun57
import T22.RankMarkedProof57
import T22.RefGateProof5
import T22.MomentMarkBound57

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid57 : ∀ j, costs witness57 j = true := by decide +kernel
private theorem sum57 : enough book57 job57 units57 := by unfold enough;decide +kernel

theorem closed57 : Solved task57 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word57 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task57.verified⟩
  have f : Forced Y (graph .r264) word57 := forced_of_check (r:=.r264) hc task57.verified
  exact conclude book57 job57 bank57 extra57 units57 s hc rows57 paid57 sum57
    costs57 (Band.Tight.scanned book57 job57 allowance57 s rows57 (by decide +kernel) Piece.scan57)
    (gate_total job57 rfl rfl s (gateNonneg57 s)) rfl
    (checked57 s f) (bound57 s hc)

#print axioms closed57
end T22.Moment.Marked
