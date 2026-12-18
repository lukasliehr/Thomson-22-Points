import T22.FaceMarked78
import T22.FaceMarkedConclusion
import T22.FaceMarkedRun78
import T22.RankMarkedProof78
import T22.RefGateProof7
import T22.MomentMarkBound78

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid78 : ∀ j, costs witness78 j = true := by decide +kernel
private theorem sum78 : enough book78 job78 units78 := by unfold enough;decide +kernel

theorem closed78 : Solved task78 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word78 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task78.verified⟩
  have f : Forced Y (graph .r264) word78 := forced_of_check (r:=.r264) hc task78.verified
  have req : Required true Y (graph .r264) word78 := fun _ => exact78 s
  exact conclude book78 job78 bank78 extra78 units78 s hc rows78 paid78 sum78
    costs78 (Swift.scanned book78 job78 true s req rows78 (by decide +kernel) Piece.scan78)
    (gate_total job78 rfl rfl s (gateNonneg78 s)) rfl
    (checked78 s f) (bound78 s hc)

#print axioms closed78
end T22.Moment.Marked
