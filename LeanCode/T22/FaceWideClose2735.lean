import T22.FaceMarkedConclusion
import T22.FaceWideRun2735
import T22.RankWideProof2735
import T22.RefWideGate4
import T22.MomentWideBound2735

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid2735 : ∀ j, Piece.costs wideWitness2735 j = true := by decide +kernel
private theorem sum2735 : Piece.enough book2735 job2735 wideUnits2735 := by unfold Piece.enough;decide +kernel

theorem closed2735 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 2735) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup2735 h
  have f : Forced Y (Census.weak.row 2735) wideWord2735 := wideForced2735
  have hc : Endgame.Holds (Endgame.marking job2735.mesh Y) job2735.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book2735 job2735 wideBank2735 wideExtra2735 wideUnits2735 s hc wideRows2735
    paid2735 sum2735 costs2735 (Tight.scanned book2735 job2735 allowance2735 s wideRows2735 (by decide +kernel) scan2735)
    (Piece.gate_total job2735 rfl rfl s (wideGateNonneg2735 s)) rfl
    (wideChecked2735 s f) (wideBound2735 s)

#print axioms closed2735
end T22.Price.Wide
