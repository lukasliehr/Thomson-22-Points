import T22.FaceMarkedConclusion
import T22.FaceMarkedRun12
import T22.RankMarkedProof12
import T22.RefGateProof1
import T22.MomentMarkBound12

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid12 : ∀ j, costs witness12 j = true := by decide +kernel
private theorem sum12 : enough book12 job12 units12 := by unfold enough;decide +kernel

theorem closed12 : Solved task12 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word12 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task12.verified⟩
  have f : Forced Y (graph .r262) word12 := forced_of_check (r:=.r262) hc task12.verified
  have req : Required false Y (graph .r262) word12 := fun h => (Bool.false_ne_true h).elim
  exact conclude book12 job12 bank12 extra12 units12 s hc rows12 paid12 sum12
    costs12 (Two.scanned book12 job12 false s req rows12 (by decide +kernel) Piece.scan12)
    (gate_total job12 rfl rfl s (gateNonneg12 s)) rfl
    (checked12 s f) (bound12 s hc)

#print axioms closed12
end T22.Moment.Marked
