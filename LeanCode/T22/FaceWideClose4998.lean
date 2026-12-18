import T22.FaceMarkedConclusion
import T22.FaceWideRun4998
import T22.RankWideProof4998
import T22.RefWideGate4
import T22.MomentWideBound4998

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid4998 : ∀ j, Piece.costs wideWitness4998 j = true := by decide +kernel
private theorem sum4998 : Piece.enough book4998 job4998 wideUnits4998 := by unfold Piece.enough;decide +kernel

theorem closed4998 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 4998) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup4998 h
  have f : Forced Y (Census.weak.row 4998) wideWord4998 := wideForced4998
  have hc : Endgame.Holds (Endgame.marking job4998.mesh Y) job4998.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book4998 job4998 wideBank4998 wideExtra4998 wideUnits4998 s hc wideRows4998
    paid4998 sum4998 costs4998 (Tight.scanned book4998 job4998 allowance4998 s wideRows4998 (by decide +kernel) scan4998)
    (Piece.gate_total job4998 rfl rfl s (wideGateNonneg4998 s)) rfl
    (wideChecked4998 s f) (wideBound4998 s)

#print axioms closed4998
end T22.Price.Wide
