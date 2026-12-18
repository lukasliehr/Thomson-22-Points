import T22.FaceMarkedConclusion
import T22.FaceWideRun334
import T22.RankWideProof334
import T22.RefWideGate1
import T22.MomentWideBound334

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid334 : ∀ j, Piece.costs wideWitness334 j = true := by decide +kernel
private theorem sum334 : Piece.enough book334 job334 wideUnits334 := by unfold Piece.enough;decide +kernel

theorem closed334 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 334) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup334 h
  have f : Forced Y (Census.weak.row 334) wideWord334 := wideForced334
  have hc : Endgame.Holds (Endgame.marking job334.mesh Y) job334.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book334 job334 wideBank334 wideExtra334 wideUnits334 s hc wideRows334
    paid334 sum334 costs334 (Tight.scanned book334 job334 allowance334 s wideRows334 (by decide +kernel) scan334)
    (Piece.gate_total job334 rfl rfl s (wideGateNonneg334 s)) rfl
    (wideChecked334 s f) (wideBound334 s)

#print axioms closed334
end T22.Price.Wide
