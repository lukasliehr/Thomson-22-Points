import T22.FaceMarkedConclusion
import T22.FaceWideRun353
import T22.RankWideProof353
import T22.RefWideGate2
import T22.MomentWideBound353

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid353 : ∀ j, Piece.costs wideWitness353 j = true := by decide +kernel
private theorem sum353 : Piece.enough book353 job353 wideUnits353 := by unfold Piece.enough;decide +kernel

theorem closed353 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 353) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup353 h
  have f : Forced Y (Census.weak.row 353) wideWord353 := wideForced353
  have hc : Endgame.Holds (Endgame.marking job353.mesh Y) job353.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book353 job353 wideBank353 wideExtra353 wideUnits353 s hc wideRows353
    paid353 sum353 costs353 (Tight.scanned book353 job353 allowance353 s wideRows353 (by decide +kernel) scan353)
    (Piece.gate_total job353 rfl rfl s (wideGateNonneg353 s)) rfl
    (wideChecked353 s f) (wideBound353 s)

#print axioms closed353
end T22.Price.Wide
