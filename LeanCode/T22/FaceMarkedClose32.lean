import T22.FaceMarkedConclusion
import T22.FaceMarkedRun32
import T22.RankMarkedProof32
import T22.RefGateProof3
import T22.MomentMarkBound32

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid32 : ∀ j, costs witness32 j = true := by decide +kernel
private theorem sum32 : enough book32 job32 units32 := by unfold enough;decide +kernel

theorem closed32 : Solved task32 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word32 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task32.verified⟩
  have f : Forced Y (graph .r262) word32 := forced_of_check (r:=.r262) hc task32.verified
  have req : Required false Y (graph .r262) word32 := fun h => (Bool.false_ne_true h).elim
  exact conclude book32 job32 bank32 extra32 units32 s hc rows32 paid32 sum32
    costs32 (Two.scanned book32 job32 false s req rows32 (by decide +kernel) Piece.scan32)
    (gate_total job32 rfl rfl s (gateNonneg32 s)) rfl
    (checked32 s f) (bound32 s hc)

#print axioms closed32
end T22.Moment.Marked
