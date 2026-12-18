import T22.FaceMarkedConclusion
import T22.FaceMarkedRun58
import T22.RankMarkedProof58
import T22.RefGateProof5
import T22.MomentMarkBound58

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid58 : ∀ j, costs witness58 j = true := by decide +kernel
private theorem sum58 : enough book58 job58 units58 := by unfold enough;decide +kernel

theorem closed58 : Solved task58 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word58 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task58.verified⟩
  have f : Forced Y (graph .r262) word58 := forced_of_check (r:=.r262) hc task58.verified
  have req : Required false Y (graph .r262) word58 := fun h => (Bool.false_ne_true h).elim
  exact conclude book58 job58 bank58 extra58 units58 s hc rows58 paid58 sum58
    costs58 (Two.scanned book58 job58 false s req rows58 (by decide +kernel) Piece.scan58)
    (gate_total job58 rfl rfl s (gateNonneg58 s)) rfl
    (checked58 s f) (bound58 s hc)

#print axioms closed58
end T22.Moment.Marked
