import T22.FaceMarkedConclusion
import T22.FaceWideRun12217
import T22.RankWideProof12217
import T22.RefWideGate11
import T22.MomentWideBound12217

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12217 : ∀ j, Piece.costs wideWitness12217 j = true := by decide +kernel
private theorem sum12217 : Piece.enough book12217 job12217 wideUnits12217 := by unfold Piece.enough;decide +kernel

theorem closed12217 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12217) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12217 h
  have f : Forced Y (Census.weak.row 12217) wideWord12217 := wideForced12217
  have hc : Endgame.Holds (Endgame.marking job12217.mesh Y) job12217.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12217 job12217 wideBank12217 wideExtra12217 wideUnits12217 s hc wideRows12217
    paid12217 sum12217 costs12217 (Tight.scanned book12217 job12217 allowance12217 s wideRows12217 (by decide +kernel) scan12217)
    (Piece.gate_total job12217 rfl rfl s (wideGateNonneg12217 s)) rfl
    (wideChecked12217 s f) (wideBound12217 s)

#print axioms closed12217
end T22.Price.Wide
