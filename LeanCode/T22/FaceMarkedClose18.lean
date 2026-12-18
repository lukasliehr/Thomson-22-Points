import T22.FaceMarkedConclusion
import T22.FaceMarkedRun18
import T22.RankMarkedProof18
import T22.RefGateProof1
import T22.MomentMarkBound18

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid18 : ∀ j, costs witness18 j = true := by decide +kernel
private theorem sum18 : enough book18 job18 units18 := by unfold enough;decide +kernel

theorem closed18 : Solved task18 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word18 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task18.verified⟩
  have f : Forced Y (graph .r264) word18 := forced_of_check (r:=.r264) hc task18.verified
  have req : Required false Y (graph .r264) word18 := fun h => (Bool.false_ne_true h).elim
  exact conclude book18 job18 bank18 extra18 units18 s hc rows18 paid18 sum18
    costs18 (Two.scanned book18 job18 false s req rows18 (by decide +kernel) Piece.scan18)
    (gate_total job18 rfl rfl s (gateNonneg18 s)) rfl
    (checked18 s f) (bound18 s hc)

#print axioms closed18
end T22.Moment.Marked
