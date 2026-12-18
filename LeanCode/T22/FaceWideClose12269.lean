import T22.FaceMarkedConclusion
import T22.FaceWideRun12269
import T22.RankWideProof12269
import T22.RefWideGate11
import T22.MomentWideBound12269

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12269 : ∀ j, Piece.costs wideWitness12269 j = true := by decide +kernel
private theorem sum12269 : Piece.enough book12269 job12269 wideUnits12269 := by unfold Piece.enough;decide +kernel

theorem closed12269 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12269) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12269 h
  have f : Forced Y (Census.weak.row 12269) wideWord12269 := wideForced12269
  have hc : Endgame.Holds (Endgame.marking job12269.mesh Y) job12269.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12269 job12269 wideBank12269 wideExtra12269 wideUnits12269 s hc wideRows12269
    paid12269 sum12269 costs12269 (Tight.scanned book12269 job12269 allowance12269 s wideRows12269 (by decide +kernel) scan12269)
    (Piece.gate_total job12269 rfl rfl s (wideGateNonneg12269 s)) rfl
    (wideChecked12269 s f) (wideBound12269 s)

#print axioms closed12269
end T22.Price.Wide
