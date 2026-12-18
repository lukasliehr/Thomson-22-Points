import T22.FaceMarkedConclusion
import T22.FaceMarkedRun50
import T22.RankMarkedProof50
import T22.RefGateProof5
import T22.MomentMarkBound50

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid50 : ∀ j, costs witness50 j = true := by decide +kernel
private theorem sum50 : enough book50 job50 units50 := by unfold enough;decide +kernel

theorem closed50 : Solved task50 := by
  intro Y hy hc
  have s : Setup Y (graph .r5997) word50 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task50.verified⟩
  have f : Forced Y (graph .r5997) word50 := forced_of_check (r:=.r5997) hc task50.verified
  exact conclude book50 job50 bank50 extra50 units50 s hc rows50 paid50 sum50
    costs50 (Band.Tight.scanned book50 job50 allowance50 s rows50 (by decide +kernel) Piece.scan50)
    (gate_total job50 rfl rfl s (gateNonneg50 s)) rfl
    (checked50 s f) (bound50 s hc)

#print axioms closed50
end T22.Moment.Marked
