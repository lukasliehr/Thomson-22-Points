import T22.FaceMarkedConclusion
import T22.FaceMarkedRun95
import T22.RankMarkedProof95
import T22.RefGateProof9
import T22.MomentMarkBound95

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid95 : ∀ j, costs witness95 j = true := by decide +kernel
private theorem sum95 : enough book95 job95 units95 := by unfold enough;decide +kernel

theorem closed95 : Solved task95 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word95 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task95.verified⟩
  have f : Forced Y (graph .r12279) word95 := forced_of_check (r:=.r12279) hc task95.verified
  have req : Required false Y (graph .r12279) word95 := fun h => (Bool.false_ne_true h).elim
  exact conclude book95 job95 bank95 extra95 units95 s hc rows95 paid95 sum95
    costs95 (Two.scanned book95 job95 false s req rows95 (by decide +kernel) Piece.scan95)
    (gate_total job95 rfl rfl s (gateNonneg95 s)) rfl
    (checked95 s f) (bound95 s hc)

#print axioms closed95
end T22.Moment.Marked
