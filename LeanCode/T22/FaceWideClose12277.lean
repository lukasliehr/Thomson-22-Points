import T22.FaceMarkedConclusion
import T22.FaceWideRun12277
import T22.RankWideProof12277
import T22.RefWideGate11
import T22.MomentWideBound12277

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12277 : ∀ j, Piece.costs wideWitness12277 j = true := by decide +kernel
private theorem sum12277 : Piece.enough book12277 job12277 wideUnits12277 := by unfold Piece.enough;decide +kernel

theorem closed12277 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12277) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12277 h
  have f : Forced Y (Census.weak.row 12277) wideWord12277 := wideForced12277
  have hc : Endgame.Holds (Endgame.marking job12277.mesh Y) job12277.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12277 job12277 wideBank12277 wideExtra12277 wideUnits12277 s hc wideRows12277
    paid12277 sum12277 costs12277 (Tight.scanned book12277 job12277 allowance12277 s wideRows12277 (by decide +kernel) scan12277)
    (Piece.gate_total job12277 rfl rfl s (wideGateNonneg12277 s)) rfl
    (wideChecked12277 s f) (wideBound12277 s)

#print axioms closed12277
end T22.Price.Wide
