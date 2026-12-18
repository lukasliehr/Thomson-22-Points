import T22.FaceMarkedConclusion
import T22.FaceMarkedRun49
import T22.RankMarkedProof49
import T22.RefGateProof4
import T22.MomentMarkBound49

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid49 : ∀ j, costs witness49 j = true := by decide +kernel
private theorem sum49 : enough book49 job49 units49 := by unfold enough;decide +kernel

theorem closed49 : Solved task49 := by
  intro Y hy hc
  have s : Setup Y (graph .r10154) word49 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task49.verified⟩
  have f : Forced Y (graph .r10154) word49 := forced_of_check (r:=.r10154) hc task49.verified
  have req : Required false Y (graph .r10154) word49 := fun h => (Bool.false_ne_true h).elim
  exact conclude book49 job49 bank49 extra49 units49 s hc rows49 paid49 sum49
    costs49 (Swift.scanned book49 job49 false s req rows49 blank49 Piece.scan49)
    (gate_total job49 rfl rfl s (gateNonneg49 s)) rfl
    (checked49 s f) (bound49 s hc)

#print axioms closed49
end T22.Moment.Marked
