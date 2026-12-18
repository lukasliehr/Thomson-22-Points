import T22.FaceMarkedConclusion
import T22.FaceMarkedRun23
import T22.RankMarkedProof23
import T22.RefGateProof2
import T22.MomentMarkBound23

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid23 : ∀ j, costs witness23 j = true := by decide +kernel
private theorem sum23 : enough book23 job23 units23 := by unfold enough;decide +kernel

theorem closed23 : Solved task23 := by
  intro Y hy hc
  have s : Setup Y (graph .r455) word23 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task23.verified⟩
  have f : Forced Y (graph .r455) word23 := forced_of_check (r:=.r455) hc task23.verified
  have req : Required false Y (graph .r455) word23 := fun h => (Bool.false_ne_true h).elim
  exact conclude book23 job23 bank23 extra23 units23 s hc rows23 paid23 sum23
    costs23 (Two.scanned book23 job23 false s req rows23 (by decide +kernel) Piece.scan23)
    (gate_total job23 rfl rfl s (gateNonneg23 s)) rfl
    (checked23 s f) (bound23 s hc)

#print axioms closed23
end T22.Moment.Marked
