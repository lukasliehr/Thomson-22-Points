import T22.FaceMarkedConclusion
import T22.FaceWideRun2018
import T22.RankWideProof2018
import T22.RefWideGate3
import T22.MomentWideBound2018

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid2018 : ∀ j, Piece.costs wideWitness2018 j = true := by decide +kernel
private theorem sum2018 : Piece.enough book2018 job2018 wideUnits2018 := by unfold Piece.enough;decide +kernel

theorem closed2018 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 2018) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup2018 h
  have f : Forced Y (Census.weak.row 2018) wideWord2018 := wideForced2018
  have hc : Endgame.Holds (Endgame.marking job2018.mesh Y) job2018.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book2018 job2018 wideBank2018 wideExtra2018 wideUnits2018 s hc wideRows2018
    paid2018 sum2018 costs2018 (Tight.scanned book2018 job2018 allowance2018 s wideRows2018 (by decide +kernel) scan2018)
    (Piece.gate_total job2018 rfl rfl s (wideGateNonneg2018 s)) rfl
    (wideChecked2018 s f) (wideBound2018 s)

#print axioms closed2018
end T22.Price.Wide
