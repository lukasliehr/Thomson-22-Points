import T22.FaceMarkedConclusion
import T22.FaceMarkedRun80
import T22.RankMarkedProof80
import T22.RefGateProof8
import T22.MomentMarkBound80

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid80 : ∀ j, costs witness80 j = true := by decide +kernel
private theorem sum80 : enough book80 job80 units80 := by unfold enough;decide +kernel

theorem closed80 : Solved task80 := by
  intro Y hy hc
  have s : Setup Y (graph .r12279) word80 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task80.verified⟩
  have f : Forced Y (graph .r12279) word80 := forced_of_check (r:=.r12279) hc task80.verified
  have req : Required false Y (graph .r12279) word80 := fun h => (Bool.false_ne_true h).elim
  exact conclude book80 job80 bank80 extra80 units80 s hc rows80 paid80 sum80
    costs80 (Two.scanned book80 job80 false s req rows80 (by decide +kernel) Piece.scan80)
    (gate_total job80 rfl rfl s (gateNonneg80 s)) rfl
    (checked80 s f) (bound80 s hc)

#print axioms closed80
end T22.Moment.Marked
