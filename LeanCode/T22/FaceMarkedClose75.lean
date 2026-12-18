import T22.FaceMarkedConclusion
import T22.FaceMarkedRun75
import T22.RankMarkedProof75
import T22.RefGateProof7
import T22.MomentMarkBound75

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid75 : ∀ j, costs witness75 j = true := by decide +kernel
private theorem sum75 : enough book75 job75 units75 := by unfold enough;decide +kernel

theorem closed75 : Solved task75 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word75 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task75.verified⟩
  have f : Forced Y (graph .r12279) word75 := forced_of_check (r:=.r12279) hc task75.verified
  exact conclude book75 job75 bank75 extra75 units75 s hc rows75 paid75 sum75
    costs75 (Band.Tight.scanned book75 job75 allowance75 s rows75 (by decide +kernel) Piece.scan75)
    (gate_total job75 rfl rfl s (gateNonneg75 s)) rfl
    (checked75 s f) (bound75 s hc)

#print axioms closed75
end T22.Moment.Marked
