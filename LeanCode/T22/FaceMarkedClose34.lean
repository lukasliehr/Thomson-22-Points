import T22.FaceMarkedConclusion
import T22.FaceMarkedRun34
import T22.RankMarkedProof34
import T22.RefGateProof3
import T22.MomentMarkBound34

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid34 : ∀ j, costs witness34 j = true := by decide +kernel
private theorem sum34 : enough book34 job34 units34 := by unfold enough;decide +kernel

theorem closed34 : Solved task34 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word34 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task34.verified⟩
  have f : Forced Y (graph .r262) word34 := forced_of_check (r:=.r262) hc task34.verified
  have req : Required false Y (graph .r262) word34 := fun h => (Bool.false_ne_true h).elim
  exact conclude book34 job34 bank34 extra34 units34 s hc rows34 paid34 sum34
    costs34 (Two.scanned book34 job34 false s req rows34 (by decide +kernel) Piece.scan34)
    (gate_total job34 rfl rfl s (gateNonneg34 s)) rfl
    (checked34 s f) (bound34 s hc)

#print axioms closed34
end T22.Moment.Marked
