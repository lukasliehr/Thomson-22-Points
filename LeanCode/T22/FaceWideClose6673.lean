import T22.FaceMarkedConclusion
import T22.FaceWideRun6673
import T22.RankWideProof6673
import T22.RefWideGate6
import T22.MomentWideBound6673

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6673 : ∀ j, Piece.costs wideWitness6673 j = true := by decide +kernel
private theorem sum6673 : Piece.enough book6673 job6673 wideUnits6673 := by unfold Piece.enough;decide +kernel

theorem closed6673 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6673) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6673 h
  have f : Forced Y (Census.weak.row 6673) wideWord6673 := wideForced6673
  have hc : Endgame.Holds (Endgame.marking job6673.mesh Y) job6673.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6673 job6673 wideBank6673 wideExtra6673 wideUnits6673 s hc wideRows6673
    paid6673 sum6673 costs6673 (Tight.scanned book6673 job6673 allowance6673 s wideRows6673 (by decide +kernel) scan6673)
    (Piece.gate_total job6673 rfl rfl s (wideGateNonneg6673 s)) rfl
    (wideChecked6673 s f) (wideBound6673 s)

#print axioms closed6673
end T22.Price.Wide
