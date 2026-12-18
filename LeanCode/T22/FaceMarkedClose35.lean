import T22.FaceMarkedConclusion
import T22.FaceMarkedRun35
import T22.RankMarkedProof35
import T22.RefGateProof3
import T22.MomentMarkBound35

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid35 : ∀ j, costs witness35 j = true := by decide +kernel
private theorem sum35 : enough book35 job35 units35 := by unfold enough;decide +kernel

theorem closed35 : Solved task35 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word35 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task35.verified⟩
  have f : Forced Y (graph .r264) word35 := forced_of_check (r:=.r264) hc task35.verified
  exact conclude book35 job35 bank35 extra35 units35 s hc rows35 paid35 sum35
    costs35 (Band.Tight.scanned book35 job35 allowance35 s rows35 (by decide +kernel) Piece.scan35)
    (gate_total job35 rfl rfl s (gateNonneg35 s)) rfl
    (checked35 s f) (bound35 s hc)

#print axioms closed35
end T22.Moment.Marked
