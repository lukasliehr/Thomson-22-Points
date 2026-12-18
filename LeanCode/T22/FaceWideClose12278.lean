import T22.FaceMarkedConclusion
import T22.FaceWideRun12278
import T22.RankWideProof12278
import T22.RefWideGate12
import T22.MomentWideBound12278

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12278 : ∀ j, Piece.costs wideWitness12278 j = true := by decide +kernel
private theorem sum12278 : Piece.enough book12278 job12278 wideUnits12278 := by unfold Piece.enough;decide +kernel

theorem closed12278 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12278) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12278 h
  have f : Forced Y (Census.weak.row 12278) wideWord12278 := wideForced12278
  have hc : Endgame.Holds (Endgame.marking job12278.mesh Y) job12278.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12278 job12278 wideBank12278 wideExtra12278 wideUnits12278 s hc wideRows12278
    paid12278 sum12278 costs12278 (Tight.scanned book12278 job12278 allowance12278 s wideRows12278 (by decide +kernel) scan12278)
    (Piece.gate_total job12278 rfl rfl s (wideGateNonneg12278 s)) rfl
    (wideChecked12278 s f) (wideBound12278 s)

#print axioms closed12278
end T22.Price.Wide
