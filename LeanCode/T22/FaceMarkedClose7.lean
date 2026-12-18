import T22.FaceMarkedConclusion
import T22.FaceMarkedRun7
import T22.RankMarkedProof7
import T22.RefGateProof0
import T22.MomentMarkBound7

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid7 : ∀ j, costs witness7 j = true := by decide +kernel
private theorem sum7 : enough book7 job7 units7 := by unfold enough;decide +kernel

theorem closed7 : Solved task7 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word7 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task7.verified⟩
  have f : Forced Y (graph .r12279) word7 := forced_of_check (r:=.r12279) hc task7.verified
  have req : Required false Y (graph .r12279) word7 := fun h => (Bool.false_ne_true h).elim
  exact conclude book7 job7 bank7 extra7 units7 s hc rows7 paid7 sum7
    costs7 (Swift.scanned book7 job7 false s req rows7 (by decide +kernel) Piece.scan7)
    (gate_total job7 rfl rfl s (gateNonneg7 s)) rfl
    (checked7 s f) (bound7 s hc)

#print axioms closed7
end T22.Moment.Marked
