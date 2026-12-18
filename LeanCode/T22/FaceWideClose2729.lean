import T22.FaceMarkedConclusion
import T22.FaceWideRun2729
import T22.RankWideProof2729
import T22.RefWideGate4
import T22.MomentWideBound2729

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid2729 : ∀ j, Piece.costs wideWitness2729 j = true := by decide +kernel
private theorem sum2729 : Piece.enough book2729 job2729 wideUnits2729 := by unfold Piece.enough;decide +kernel

theorem closed2729 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 2729) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup2729 h
  have f : Forced Y (Census.weak.row 2729) wideWord2729 := wideForced2729
  have hc : Endgame.Holds (Endgame.marking job2729.mesh Y) job2729.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book2729 job2729 wideBank2729 wideExtra2729 wideUnits2729 s hc wideRows2729
    paid2729 sum2729 costs2729 (Tight.scanned book2729 job2729 allowance2729 s wideRows2729 (by decide +kernel) scan2729)
    (Piece.gate_total job2729 rfl rfl s (wideGateNonneg2729 s)) rfl
    (wideChecked2729 s f) (wideBound2729 s)

#print axioms closed2729
end T22.Price.Wide
