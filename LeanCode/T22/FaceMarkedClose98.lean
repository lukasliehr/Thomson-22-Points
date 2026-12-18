import T22.FaceMarkedConclusion
import T22.FaceMarkedRun98
import T22.RankMarkedProof98
import T22.RefGateProof9
import T22.MomentMarkBound98

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid98 : ∀ j, costs witness98 j = true := by decide +kernel
private theorem sum98 : enough book98 job98 units98 := by unfold enough;decide +kernel

theorem closed98 : Solved task98 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word98 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task98.verified⟩
  have f : Forced Y (graph .r264) word98 := forced_of_check (r:=.r264) hc task98.verified
  have req : Required false Y (graph .r264) word98 := fun h => (Bool.false_ne_true h).elim
  exact conclude book98 job98 bank98 extra98 units98 s hc rows98 paid98 sum98
    costs98 (Two.scanned book98 job98 false s req rows98 (by decide +kernel) Piece.scan98)
    (gate_total job98 rfl rfl s (gateNonneg98 s)) rfl
    (checked98 s f) (bound98 s hc)

#print axioms closed98
end T22.Moment.Marked
