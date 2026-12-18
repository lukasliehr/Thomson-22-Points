import T22.FaceMarkedConclusion
import T22.FaceWideRun14100
import T22.RankWideProof14100
import T22.RefWideGate12
import T22.MomentWideBound14100

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14100 : ∀ j, Piece.costs wideWitness14100 j = true := by decide +kernel
private theorem sum14100 : Piece.enough book14100 job14100 wideUnits14100 := by unfold Piece.enough;decide +kernel

theorem closed14100 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14100) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14100 h
  have f : Forced Y (Census.weak.row 14100) wideWord14100 := wideForced14100
  have hc : Endgame.Holds (Endgame.marking job14100.mesh Y) job14100.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14100 job14100 wideBank14100 wideExtra14100 wideUnits14100 s hc wideRows14100
    paid14100 sum14100 costs14100 (Tight.scanned book14100 job14100 allowance14100 s wideRows14100 (by decide +kernel) scan14100)
    (Piece.gate_total job14100 rfl rfl s (wideGateNonneg14100 s)) rfl
    (wideChecked14100 s f) (wideBound14100 s)

#print axioms closed14100
end T22.Price.Wide
