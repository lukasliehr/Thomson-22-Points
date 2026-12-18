import T22.FaceMarkedConclusion
import T22.FaceWideRun259
import T22.RankWideProof259
import T22.RefWideGate1
import T22.MomentWideBound259

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid259 : ∀ j, Piece.costs wideWitness259 j = true := by decide +kernel
private theorem sum259 : Piece.enough book259 job259 wideUnits259 := by unfold Piece.enough;decide +kernel

theorem closed259 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 259) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup259 h
  have f : Forced Y (Census.weak.row 259) wideWord259 := wideForced259
  have hc : Endgame.Holds (Endgame.marking job259.mesh Y) job259.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book259 job259 wideBank259 wideExtra259 wideUnits259 s hc wideRows259
    paid259 sum259 costs259 (Tight.scanned book259 job259 allowance259 s wideRows259 (by decide +kernel) scan259)
    (Piece.gate_total job259 rfl rfl s (wideGateNonneg259 s)) rfl
    (wideChecked259 s f) (wideBound259 s)

#print axioms closed259
end T22.Price.Wide
