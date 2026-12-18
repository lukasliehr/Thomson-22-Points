import T22.FaceMarkedConclusion
import T22.FaceWideRun9329
import T22.RankWideProof9329
import T22.RefWideGate9
import T22.MomentWideBound9329

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid9329 : ∀ j, Piece.costs wideWitness9329 j = true := by decide +kernel
private theorem sum9329 : Piece.enough book9329 job9329 wideUnits9329 := by unfold Piece.enough;decide +kernel

theorem closed9329 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 9329) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup9329 h
  have f : Forced Y (Census.weak.row 9329) wideWord9329 := wideForced9329
  have hc : Endgame.Holds (Endgame.marking job9329.mesh Y) job9329.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book9329 job9329 wideBank9329 wideExtra9329 wideUnits9329 s hc wideRows9329
    paid9329 sum9329 costs9329 (Tight.scanned book9329 job9329 allowance9329 s wideRows9329 (by decide +kernel) scan9329)
    (Piece.gate_total job9329 rfl rfl s (wideGateNonneg9329 s)) rfl
    (wideChecked9329 s f) (wideBound9329 s)

#print axioms closed9329
end T22.Price.Wide
