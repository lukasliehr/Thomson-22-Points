import T22.FaceMarkedConclusion
import T22.FaceWideRun12275
import T22.RankWideProof12275
import T22.RefWideGate11
import T22.MomentWideBound12275

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12275 : ∀ j, Piece.costs wideWitness12275 j = true := by decide +kernel
private theorem sum12275 : Piece.enough book12275 job12275 wideUnits12275 := by unfold Piece.enough;decide +kernel

theorem closed12275 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12275) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12275 h
  have f : Forced Y (Census.weak.row 12275) wideWord12275 := wideForced12275
  have hc : Endgame.Holds (Endgame.marking job12275.mesh Y) job12275.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12275 job12275 wideBank12275 wideExtra12275 wideUnits12275 s hc wideRows12275
    paid12275 sum12275 costs12275 (Tight.scanned book12275 job12275 allowance12275 s wideRows12275 (by decide +kernel) scan12275)
    (Piece.gate_total job12275 rfl rfl s (wideGateNonneg12275 s)) rfl
    (wideChecked12275 s f) (wideBound12275 s)

#print axioms closed12275
end T22.Price.Wide
