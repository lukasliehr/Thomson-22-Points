import T22.FaceMarkedConclusion
import T22.FaceMarkedRun38
import T22.RankMarkedProof38
import T22.RefGateProof3
import T22.MomentMarkBound38

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid38 : ∀ j, costs witness38 j = true := by decide +kernel
private theorem sum38 : enough book38 job38 units38 := by unfold enough;decide +kernel

theorem closed38 : Solved task38 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word38 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task38.verified⟩
  have f : Forced Y (graph .r264) word38 := forced_of_check (r:=.r264) hc task38.verified
  exact conclude book38 job38 bank38 extra38 units38 s hc rows38 paid38 sum38
    costs38 (Band.Tight.scanned book38 job38 allowance38 s rows38 (by decide +kernel) Piece.scan38)
    (gate_total job38 rfl rfl s (gateNonneg38 s)) rfl
    (checked38 s f) (bound38 s hc)

#print axioms closed38
end T22.Moment.Marked
