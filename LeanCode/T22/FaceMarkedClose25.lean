import T22.FaceMarkedConclusion
import T22.FaceMarkedRun25
import T22.RankMarkedProof25
import T22.RefGateProof2
import T22.MomentMarkBound25

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid25 : ∀ j, costs witness25 j = true := by decide +kernel
private theorem sum25 : enough book25 job25 units25 := by unfold enough;decide +kernel

theorem closed25 : Solved task25 := by
  intro Y hy hc
  have s : Setup Y (graph .r455) word25 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task25.verified⟩
  have f : Forced Y (graph .r455) word25 := forced_of_check (r:=.r455) hc task25.verified
  have req : Required false Y (graph .r455) word25 := fun h => (Bool.false_ne_true h).elim
  exact conclude book25 job25 bank25 extra25 units25 s hc rows25 paid25 sum25
    costs25 (Two.scanned book25 job25 false s req rows25 (by decide +kernel) Piece.scan25)
    (gate_total job25 rfl rfl s (gateNonneg25 s)) rfl
    (checked25 s f) (bound25 s hc)

#print axioms closed25
end T22.Moment.Marked
