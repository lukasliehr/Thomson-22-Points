import T22.FaceMarkedConclusion
import T22.FaceWideRun6668
import T22.RankWideProof6668
import T22.RefWideGate6
import T22.MomentWideBound6668

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6668 : ∀ j, Piece.costs wideWitness6668 j = true := by decide +kernel
private theorem sum6668 : Piece.enough book6668 job6668 wideUnits6668 := by unfold Piece.enough;decide +kernel

theorem closed6668 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6668) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6668 h
  have f : Forced Y (Census.weak.row 6668) wideWord6668 := wideForced6668
  have hc : Endgame.Holds (Endgame.marking job6668.mesh Y) job6668.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6668 job6668 wideBank6668 wideExtra6668 wideUnits6668 s hc wideRows6668
    paid6668 sum6668 costs6668 (Tight.scanned book6668 job6668 allowance6668 s wideRows6668 (by decide +kernel) scan6668)
    (Piece.gate_total job6668 rfl rfl s (wideGateNonneg6668 s)) rfl
    (wideChecked6668 s f) (wideBound6668 s)

#print axioms closed6668
end T22.Price.Wide
