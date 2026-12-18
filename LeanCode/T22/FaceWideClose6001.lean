import T22.FaceMarkedConclusion
import T22.FaceWideRun6001
import T22.RankWideProof6001
import T22.RefWideGate0
import T22.MomentWideBound6001

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6001 : ∀ j, Piece.costs wideWitness6001 j = true := by decide +kernel
private theorem sum6001 : Piece.enough book6001 job6001 wideUnits6001 := by unfold Piece.enough;decide +kernel

theorem closed6001 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6001) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6001 h
  have f : Forced Y (Census.weak.row 6001) wideWord6001 := wideForced6001
  have hc : Endgame.Holds (Endgame.marking job6001.mesh Y) job6001.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6001 job6001 wideBank6001 wideExtra6001 wideUnits6001 s hc wideRows6001
    paid6001 sum6001 costs6001 (Tight.scanned book6001 job6001 allowance6001 s wideRows6001 (by decide +kernel) scan6001)
    (Piece.gate_total job6001 rfl rfl s (wideGateNonneg6001 s)) rfl
    (wideChecked6001 s f) (wideBound6001 s)

#print axioms closed6001
end T22.Price.Wide
