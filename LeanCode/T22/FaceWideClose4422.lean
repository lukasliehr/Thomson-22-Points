import T22.FaceMarkedConclusion
import T22.FaceWideRun4422
import T22.RankWideProof4422
import T22.RefWideGate4
import T22.MomentWideBound4422

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid4422 : ∀ j, Piece.costs wideWitness4422 j = true := by decide +kernel
private theorem sum4422 : Piece.enough book4422 job4422 wideUnits4422 := by unfold Piece.enough;decide +kernel

theorem closed4422 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 4422) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup4422 h
  have f : Forced Y (Census.weak.row 4422) wideWord4422 := wideForced4422
  have hc : Endgame.Holds (Endgame.marking job4422.mesh Y) job4422.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book4422 job4422 wideBank4422 wideExtra4422 wideUnits4422 s hc wideRows4422
    paid4422 sum4422 costs4422 (Tight.scanned book4422 job4422 allowance4422 s wideRows4422 (by decide +kernel) scan4422)
    (Piece.gate_total job4422 rfl rfl s (wideGateNonneg4422 s)) rfl
    (wideChecked4422 s f) (wideBound4422 s)

#print axioms closed4422
end T22.Price.Wide
