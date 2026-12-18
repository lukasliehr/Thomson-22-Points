import T22.FaceMarkedConclusion
import T22.FaceMarkedRun51
import T22.RankMarkedProof51
import T22.RefGateProof5
import T22.MomentMarkBound51

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid51 : ∀ j, costs witness51 j = true := by decide +kernel
private theorem sum51 : enough book51 job51 units51 := by unfold enough;decide +kernel

theorem closed51 : Solved task51 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word51 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task51.verified⟩
  have f : Forced Y (graph .r12279) word51 := forced_of_check (r:=.r12279) hc task51.verified
  exact conclude book51 job51 bank51 extra51 units51 s hc rows51 paid51 sum51
    costs51 (Band.Tight.scanned book51 job51 allowance51 s rows51 (by decide +kernel) Piece.scan51)
    (gate_total job51 rfl rfl s (gateNonneg51 s)) rfl
    (checked51 s f) (bound51 s hc)

#print axioms closed51
end T22.Moment.Marked
