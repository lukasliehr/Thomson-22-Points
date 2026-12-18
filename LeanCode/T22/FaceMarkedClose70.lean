import T22.FaceMarkedConclusion
import T22.FaceMarkedRun70
import T22.RankMarkedProof70
import T22.RefGateProof7
import T22.MomentMarkBound70

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid70 : ∀ j, costs witness70 j = true := by decide +kernel
private theorem sum70 : enough book70 job70 units70 := by unfold enough;decide +kernel

theorem closed70 : Solved task70 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word70 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task70.verified⟩
  have f : Forced Y (graph .r264) word70 := forced_of_check (r:=.r264) hc task70.verified
  exact conclude book70 job70 bank70 extra70 units70 s hc rows70 paid70 sum70
    costs70 (Band.Tight.scanned book70 job70 allowance70 s rows70 (by decide +kernel) Piece.scan70)
    (gate_total job70 rfl rfl s (gateNonneg70 s)) rfl
    (checked70 s f) (bound70 s hc)

#print axioms closed70
end T22.Moment.Marked
