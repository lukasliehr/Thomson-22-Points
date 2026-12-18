import T22.FaceMarkedConclusion
import T22.FaceWideRun4010
import T22.RankWideProof4010
import T22.RefWideGate4
import T22.MomentWideBound4010

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid4010 : ∀ j, Piece.costs wideWitness4010 j = true := by decide +kernel
private theorem sum4010 : Piece.enough book4010 job4010 wideUnits4010 := by unfold Piece.enough;decide +kernel

theorem closed4010 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 4010) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup4010 h
  have f : Forced Y (Census.weak.row 4010) wideWord4010 := wideForced4010
  have hc : Endgame.Holds (Endgame.marking job4010.mesh Y) job4010.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book4010 job4010 wideBank4010 wideExtra4010 wideUnits4010 s hc wideRows4010
    paid4010 sum4010 costs4010 (Tight.scanned book4010 job4010 allowance4010 s wideRows4010 (by decide +kernel) scan4010)
    (Piece.gate_total job4010 rfl rfl s (wideGateNonneg4010 s)) rfl
    (wideChecked4010 s f) (wideBound4010 s)

#print axioms closed4010
end T22.Price.Wide
