import T22.FaceMarkedConclusion
import T22.FaceWideRun12040
import T22.RankWideProof12040
import T22.RefWideGate11
import T22.MomentWideBound12040

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12040 : ∀ j, Piece.costs wideWitness12040 j = true := by decide +kernel
private theorem sum12040 : Piece.enough book12040 job12040 wideUnits12040 := by unfold Piece.enough;decide +kernel

theorem closed12040 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12040) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12040 h
  have f : Forced Y (Census.weak.row 12040) wideWord12040 := wideForced12040
  have hc : Endgame.Holds (Endgame.marking job12040.mesh Y) job12040.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12040 job12040 wideBank12040 wideExtra12040 wideUnits12040 s hc wideRows12040
    paid12040 sum12040 costs12040 (Tight.scanned book12040 job12040 allowance12040 s wideRows12040 (by decide +kernel) scan12040)
    (Piece.gate_total job12040 rfl rfl s (wideGateNonneg12040 s)) rfl
    (wideChecked12040 s f) (wideBound12040 s)

#print axioms closed12040
end T22.Price.Wide
