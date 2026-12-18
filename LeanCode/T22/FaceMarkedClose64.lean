import T22.FaceMarkedConclusion
import T22.FaceMarkedRun64
import T22.RankMarkedProof64
import T22.RefGateProof6
import T22.MomentMarkBound64

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid64 : ∀ j, costs witness64 j = true := by decide +kernel
private theorem sum64 : enough book64 job64 units64 := by unfold enough;decide +kernel

theorem closed64 : Solved task64 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word64 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task64.verified⟩
  have f : Forced Y (graph .r264) word64 := forced_of_check (r:=.r264) hc task64.verified
  exact conclude book64 job64 bank64 extra64 units64 s hc rows64 paid64 sum64
    costs64 (Band.Tight.scanned book64 job64 allowance64 s rows64 (by decide +kernel) Piece.scan64)
    (gate_total job64 rfl rfl s (gateNonneg64 s)) rfl
    (checked64 s f) (bound64 s hc)

#print axioms closed64
end T22.Moment.Marked
