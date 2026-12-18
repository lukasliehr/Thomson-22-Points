import T22.FaceMarkedConclusion
import T22.FaceMarkedRun109
import T22.RankMarkedProof109
import T22.RefGateProof10
import T22.MomentMarkBound109

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid109 : ∀ j, costs witness109 j = true := by decide +kernel
private theorem sum109 : enough book109 job109 units109 := by unfold enough;decide +kernel

theorem closed109 : Solved task109 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word109 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task109.verified⟩
  have f : Forced Y (graph .r264) word109 := forced_of_check (r:=.r264) hc task109.verified
  exact conclude book109 job109 bank109 extra109 units109 s hc rows109 paid109 sum109
    costs109 (Band.Tight.scanned book109 job109 allowance109 s rows109 (by decide +kernel) Piece.scan109)
    (gate_total job109 rfl rfl s (gateNonneg109 s)) rfl
    (checked109 s f) (bound109 s hc)

#print axioms closed109
end T22.Moment.Marked
