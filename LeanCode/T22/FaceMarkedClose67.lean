import T22.FaceMarkedConclusion
import T22.FaceMarkedRun67
import T22.RankMarkedProof67
import T22.RefGateProof6
import T22.MomentMarkBound67

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid67 : ∀ j, costs witness67 j = true := by decide +kernel
private theorem sum67 : enough book67 job67 units67 := by unfold enough;decide +kernel

theorem closed67 : Solved task67 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word67 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task67.verified⟩
  have f : Forced Y (graph .r12279) word67 := forced_of_check (r:=.r12279) hc task67.verified
  exact conclude book67 job67 bank67 extra67 units67 s hc rows67 paid67 sum67
    costs67 (Band.Tight.scanned book67 job67 allowance67 s rows67 (by decide +kernel) Piece.scan67)
    (gate_total job67 rfl rfl s (gateNonneg67 s)) rfl
    (checked67 s f) (bound67 s hc)

#print axioms closed67
end T22.Moment.Marked
