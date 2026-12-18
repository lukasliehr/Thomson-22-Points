import T22.FaceMarkedConclusion
import T22.FaceMarkedRun27
import T22.RankMarkedProof27
import T22.RefGateProof2
import T22.MomentMarkBound27

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid27 : ∀ j, costs witness27 j = true := by decide +kernel
private theorem sum27 : enough book27 job27 units27 := by unfold enough;decide +kernel

theorem closed27 : Solved task27 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word27 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task27.verified⟩
  have f : Forced Y (graph .r264) word27 := forced_of_check (r:=.r264) hc task27.verified
  have req : Required false Y (graph .r264) word27 := fun h => (Bool.false_ne_true h).elim
  exact conclude book27 job27 bank27 extra27 units27 s hc rows27 paid27 sum27
    costs27 (Swift.scanned book27 job27 false s req rows27 (by decide +kernel) Piece.scan27)
    (gate_total job27 rfl rfl s (gateNonneg27 s)) rfl
    (checked27 s f) (bound27 s hc)

#print axioms closed27
end T22.Moment.Marked
