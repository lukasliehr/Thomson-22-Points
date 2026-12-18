import T22.FaceMarkedConclusion
import T22.FaceMarkedRun9
import T22.RankMarkedProof9
import T22.RefGateProof0
import T22.MomentMarkBound9

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid9 : ∀ j, costs witness9 j = true := by decide +kernel
private theorem sum9 : enough book9 job9 units9 := by unfold enough;decide +kernel

theorem closed9 : Solved task9 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word9 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task9.verified⟩
  have f : Forced Y (graph .r262) word9 := forced_of_check (r:=.r262) hc task9.verified
  have req : Required false Y (graph .r262) word9 := fun h => (Bool.false_ne_true h).elim
  exact conclude book9 job9 bank9 extra9 units9 s hc rows9 paid9 sum9
    costs9 (Two.scanned book9 job9 false s req rows9 (by decide +kernel) Piece.scan9)
    (gate_total job9 rfl rfl s (gateNonneg9 s)) rfl
    (checked9 s f) (bound9 s hc)

#print axioms closed9
end T22.Moment.Marked
