import T22.FaceMarkedConclusion
import T22.FaceWideRun12043
import T22.RankWideProof12043
import T22.RefWideGate11
import T22.MomentWideBound12043

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12043 : ∀ j, Piece.costs wideWitness12043 j = true := by decide +kernel
private theorem sum12043 : Piece.enough book12043 job12043 wideUnits12043 := by unfold Piece.enough;decide +kernel

theorem closed12043 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12043) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12043 h
  have f : Forced Y (Census.weak.row 12043) wideWord12043 := wideForced12043
  have hc : Endgame.Holds (Endgame.marking job12043.mesh Y) job12043.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12043 job12043 wideBank12043 wideExtra12043 wideUnits12043 s hc wideRows12043
    paid12043 sum12043 costs12043 (Tight.scanned book12043 job12043 allowance12043 s wideRows12043 (by decide +kernel) scan12043)
    (Piece.gate_total job12043 rfl rfl s (wideGateNonneg12043 s)) rfl
    (wideChecked12043 s f) (wideBound12043 s)

#print axioms closed12043
end T22.Price.Wide
