import T22.FaceMarkedConclusion
import T22.FaceMarkedRun43
import T22.RankMarkedProof43
import T22.RefGateProof4
import T22.MomentMarkBound43

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid43 : ∀ j, costs witness43 j = true := by decide +kernel
private theorem sum43 : enough book43 job43 units43 := by unfold enough;decide +kernel

theorem closed43 : Solved task43 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word43 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task43.verified⟩
  have f : Forced Y (graph .r264) word43 := forced_of_check (r:=.r264) hc task43.verified
  have req : Required false Y (graph .r264) word43 := fun h => (Bool.false_ne_true h).elim
  exact conclude book43 job43 bank43 extra43 units43 s hc rows43 paid43 sum43
    costs43 (Two.scanned book43 job43 false s req rows43 (by decide +kernel) Piece.scan43)
    (gate_total job43 rfl rfl s (gateNonneg43 s)) rfl
    (checked43 s f) (bound43 s hc)

#print axioms closed43
end T22.Moment.Marked
