import T22.FaceMarkedConclusion
import T22.FaceMarkedRun56
import T22.RankMarkedProof56
import T22.RefGateProof5
import T22.MomentMarkBound56

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid56 : ∀ j, costs witness56 j = true := by decide +kernel
private theorem sum56 : enough book56 job56 units56 := by unfold enough;decide +kernel

theorem closed56 : Solved task56 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word56 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task56.verified⟩
  have f : Forced Y (graph .r262) word56 := forced_of_check (r:=.r262) hc task56.verified
  have req : Required false Y (graph .r262) word56 := fun h => (Bool.false_ne_true h).elim
  exact conclude book56 job56 bank56 extra56 units56 s hc rows56 paid56 sum56
    costs56 (Two.scanned book56 job56 false s req rows56 (by decide +kernel) Piece.scan56)
    (gate_total job56 rfl rfl s (gateNonneg56 s)) rfl
    (checked56 s f) (bound56 s hc)

#print axioms closed56
end T22.Moment.Marked
