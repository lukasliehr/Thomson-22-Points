import T22.FaceMarkedConclusion
import T22.FaceMarkedRun14
import T22.RankMarkedProof14
import T22.RefGateProof1
import T22.MomentMarkBound14

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid14 : ∀ j, costs witness14 j = true := by decide +kernel
private theorem sum14 : enough book14 job14 units14 := by unfold enough;decide +kernel

theorem closed14 : Solved task14 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word14 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task14.verified⟩
  have f : Forced Y (graph .r262) word14 := forced_of_check (r:=.r262) hc task14.verified
  have req : Required false Y (graph .r262) word14 := fun h => (Bool.false_ne_true h).elim
  exact conclude book14 job14 bank14 extra14 units14 s hc rows14 paid14 sum14
    costs14 (Two.scanned book14 job14 false s req rows14 (by decide +kernel) Piece.scan14)
    (gate_total job14 rfl rfl s (gateNonneg14 s)) rfl
    (checked14 s f) (bound14 s hc)

#print axioms closed14
end T22.Moment.Marked
