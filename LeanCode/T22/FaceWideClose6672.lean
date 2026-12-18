import T22.FaceMarkedConclusion
import T22.FaceWideRun6672
import T22.RankWideProof6672
import T22.RefWideGate6
import T22.MomentWideBound6672

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6672 : ∀ j, Piece.costs wideWitness6672 j = true := by decide +kernel
private theorem sum6672 : Piece.enough book6672 job6672 wideUnits6672 := by unfold Piece.enough;decide +kernel

theorem closed6672 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6672) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6672 h
  have f : Forced Y (Census.weak.row 6672) wideWord6672 := wideForced6672
  have hc : Endgame.Holds (Endgame.marking job6672.mesh Y) job6672.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6672 job6672 wideBank6672 wideExtra6672 wideUnits6672 s hc wideRows6672
    paid6672 sum6672 costs6672 (Tight.scanned book6672 job6672 allowance6672 s wideRows6672 (by decide +kernel) scan6672)
    (Piece.gate_total job6672 rfl rfl s (wideGateNonneg6672 s)) rfl
    (wideChecked6672 s f) (wideBound6672 s)

#print axioms closed6672
end T22.Price.Wide
