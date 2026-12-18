import T22.FaceMarkedConclusion
import T22.FaceWideRun6677
import T22.RankWideProof6677
import T22.RefWideGate6
import T22.MomentWideBound6677

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6677 : ∀ j, Piece.costs wideWitness6677 j = true := by decide +kernel
private theorem sum6677 : Piece.enough book6677 job6677 wideUnits6677 := by unfold Piece.enough;decide +kernel

theorem closed6677 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6677) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6677 h
  have f : Forced Y (Census.weak.row 6677) wideWord6677 := wideForced6677
  have hc : Endgame.Holds (Endgame.marking job6677.mesh Y) job6677.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6677 job6677 wideBank6677 wideExtra6677 wideUnits6677 s hc wideRows6677
    paid6677 sum6677 costs6677 (Tight.scanned book6677 job6677 allowance6677 s wideRows6677 (by decide +kernel) scan6677)
    (Piece.gate_total job6677 rfl rfl s (wideGateNonneg6677 s)) rfl
    (wideChecked6677 s f) (wideBound6677 s)

#print axioms closed6677
end T22.Price.Wide
