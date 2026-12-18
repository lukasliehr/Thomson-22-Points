import T22.FaceMarkedConclusion
import T22.FaceMarkedRun107
import T22.RankMarkedProof107
import T22.RefGateProof10
import T22.MomentMarkBound107

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid107 : ∀ j, costs witness107 j = true := by decide +kernel
private theorem sum107 : enough book107 job107 units107 := by unfold enough;decide +kernel

theorem closed107 : Solved task107 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word107 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task107.verified⟩
  have f : Forced Y (graph .r262) word107 := forced_of_check (r:=.r262) hc task107.verified
  exact conclude book107 job107 bank107 extra107 units107 s hc rows107 paid107 sum107
    costs107 (Band.Tight.scanned book107 job107 allowance107 s rows107 (by decide +kernel) Piece.scan107)
    (gate_total job107 rfl rfl s (gateNonneg107 s)) rfl
    (checked107 s f) (bound107 s hc)

#print axioms closed107
end T22.Moment.Marked
