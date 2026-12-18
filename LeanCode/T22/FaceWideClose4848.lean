import T22.FaceMarkedConclusion
import T22.FaceWideRun4848
import T22.RankWideProof4848
import T22.RefWideGate4
import T22.MomentWideBound4848

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid4848 : ∀ j, Piece.costs wideWitness4848 j = true := by decide +kernel
private theorem sum4848 : Piece.enough book4848 job4848 wideUnits4848 := by unfold Piece.enough;decide +kernel

theorem closed4848 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 4848) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup4848 h
  have f : Forced Y (Census.weak.row 4848) wideWord4848 := wideForced4848
  have hc : Endgame.Holds (Endgame.marking job4848.mesh Y) job4848.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book4848 job4848 wideBank4848 wideExtra4848 wideUnits4848 s hc wideRows4848
    paid4848 sum4848 costs4848 (Tight.scanned book4848 job4848 allowance4848 s wideRows4848 (by decide +kernel) scan4848)
    (Piece.gate_total job4848 rfl rfl s (wideGateNonneg4848 s)) rfl
    (wideChecked4848 s f) (wideBound4848 s)

#print axioms closed4848
end T22.Price.Wide
