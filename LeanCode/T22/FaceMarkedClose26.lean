import T22.FaceMarkedConclusion
import T22.FaceMarkedRun26
import T22.RankMarkedProof26
import T22.RefGateProof2
import T22.MomentMarkBound26

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid26 : ∀ j, costs witness26 j = true := by decide +kernel
private theorem sum26 : enough book26 job26 units26 := by unfold enough;decide +kernel

theorem closed26 : Solved task26 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) base26 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc cover_base26⟩
  have f : Forced Y (graph .r264) base26 := forced_of_check (r:=.r264) hc cover_base26
  have req : Required false Y (graph .r264) base26 := fun h => (Bool.false_ne_true h).elim
  exact conclude book26 job26 bank26 extra26 units26 s hc rows26 paid26 sum26
    costs26 (Swift.scanned book26 job26 false s req rows26 blank26 Piece.scan26)
    (gate_total job26 rfl rfl s (gateNonneg26 s)) rfl
    (checked26 s f) (bound26 s hc)

#print axioms closed26
end T22.Moment.Marked
