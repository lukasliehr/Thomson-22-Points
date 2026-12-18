import T22.FaceMarkedConclusion
import T22.FaceMarkedRun11
import T22.RankMarkedProof11
import T22.RefGateProof1
import T22.MomentMarkBound11

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid11 : ∀ j, costs witness11 j = true := by decide +kernel
private theorem sum11 : enough book11 job11 units11 := by unfold enough;decide +kernel

theorem closed11 : Solved task11 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word11 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task11.verified⟩
  have f : Forced Y (graph .r262) word11 := forced_of_check (r:=.r262) hc task11.verified
  have req : Required false Y (graph .r262) word11 := fun h => (Bool.false_ne_true h).elim
  exact conclude book11 job11 bank11 extra11 units11 s hc rows11 paid11 sum11
    costs11 (Two.scanned book11 job11 false s req rows11 (by decide +kernel) Piece.scan11)
    (gate_total job11 rfl rfl s (gateNonneg11 s)) rfl
    (checked11 s f) (bound11 s hc)

#print axioms closed11
end T22.Moment.Marked
