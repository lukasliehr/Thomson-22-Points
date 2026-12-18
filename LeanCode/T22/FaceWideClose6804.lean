import T22.FaceMarkedConclusion
import T22.FaceWideRun6804
import T22.RankWideProof6804
import T22.RefWideGate7
import T22.MomentWideBound6804

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6804 : ∀ j, Piece.costs wideWitness6804 j = true := by decide +kernel
private theorem sum6804 : Piece.enough book6804 job6804 wideUnits6804 := by unfold Piece.enough;decide +kernel

theorem closed6804 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6804) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6804 h
  have f : Forced Y (Census.weak.row 6804) wideWord6804 := wideForced6804
  have hc : Endgame.Holds (Endgame.marking job6804.mesh Y) job6804.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6804 job6804 wideBank6804 wideExtra6804 wideUnits6804 s hc wideRows6804
    paid6804 sum6804 costs6804 (Tight.scanned book6804 job6804 allowance6804 s wideRows6804 (by decide +kernel) scan6804)
    (Piece.gate_total job6804 rfl rfl s (wideGateNonneg6804 s)) rfl
    (wideChecked6804 s f) (wideBound6804 s)

#print axioms closed6804
end T22.Price.Wide
