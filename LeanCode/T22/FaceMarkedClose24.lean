import T22.FaceMarkedConclusion
import T22.FaceMarkedRun24
import T22.RankMarkedProof24
import T22.RefGateProof2
import T22.MomentMarkBound24

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid24 : ∀ j, costs witness24 j = true := by decide +kernel
private theorem sum24 : enough book24 job24 units24 := by unfold enough;decide +kernel

theorem closed24 : Solved task24 := by
  intro Y hy hc
  have s : Setup Y (graph .r455) word24 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task24.verified⟩
  have f : Forced Y (graph .r455) word24 := forced_of_check (r:=.r455) hc task24.verified
  have req : Required false Y (graph .r455) word24 := fun h => (Bool.false_ne_true h).elim
  exact conclude book24 job24 bank24 extra24 units24 s hc rows24 paid24 sum24
    costs24 (Two.scanned book24 job24 false s req rows24 (by decide +kernel) Piece.scan24)
    (gate_total job24 rfl rfl s (gateNonneg24 s)) rfl
    (checked24 s f) (bound24 s hc)

#print axioms closed24
end T22.Moment.Marked
