import T22.FaceMarkedConclusion
import T22.FaceMarkedRun102
import T22.RankMarkedProof102
import T22.RefGateProof10
import T22.MomentMarkBound102

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid102 : ∀ j, costs witness102 j = true := by decide +kernel
private theorem sum102 : enough book102 job102 units102 := by unfold enough;decide +kernel

theorem closed102 : Solved task102 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word102 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task102.verified⟩
  have f : Forced Y (graph .r262) word102 := forced_of_check (r:=.r262) hc task102.verified
  exact conclude book102 job102 bank102 extra102 units102 s hc rows102 paid102 sum102
    costs102 (Band.Tight.scanned book102 job102 allowance102 s rows102 (by decide +kernel) Piece.scan102)
    (gate_total job102 rfl rfl s (gateNonneg102 s)) rfl
    (checked102 s f) (bound102 s hc)

#print axioms closed102
end T22.Moment.Marked
