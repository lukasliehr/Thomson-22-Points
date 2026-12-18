import T22.FaceMarkedConclusion
import T22.FaceWideRun12044
import T22.RankWideProof12044
import T22.RefWideGate11
import T22.MomentWideBound12044

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12044 : ∀ j, Piece.costs wideWitness12044 j = true := by decide +kernel
private theorem sum12044 : Piece.enough book12044 job12044 wideUnits12044 := by unfold Piece.enough;decide +kernel

theorem closed12044 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12044) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12044 h
  have f : Forced Y (Census.weak.row 12044) wideWord12044 := wideForced12044
  have hc : Endgame.Holds (Endgame.marking job12044.mesh Y) job12044.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12044 job12044 wideBank12044 wideExtra12044 wideUnits12044 s hc wideRows12044
    paid12044 sum12044 costs12044 (Tight.scanned book12044 job12044 allowance12044 s wideRows12044 (by decide +kernel) scan12044)
    (Piece.gate_total job12044 rfl rfl s (wideGateNonneg12044 s)) rfl
    (wideChecked12044 s f) (wideBound12044 s)

#print axioms closed12044
end T22.Price.Wide
