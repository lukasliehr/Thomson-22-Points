import T22.FaceMarkedConclusion
import T22.FaceWideRun6003
import T22.RankWideProof6003
import T22.RefWideGate6
import T22.MomentWideBound6003

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6003 : ∀ j, Piece.costs wideWitness6003 j = true := by decide +kernel
private theorem sum6003 : Piece.enough book6003 job6003 wideUnits6003 := by unfold Piece.enough;decide +kernel

theorem closed6003 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6003) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6003 h
  have f : Forced Y (Census.weak.row 6003) wideWord6003 := wideForced6003
  have hc : Endgame.Holds (Endgame.marking job6003.mesh Y) job6003.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6003 job6003 wideBank6003 wideExtra6003 wideUnits6003 s hc wideRows6003
    paid6003 sum6003 costs6003 (Tight.scanned book6003 job6003 allowance6003 s wideRows6003 (by decide +kernel) scan6003)
    (Piece.gate_total job6003 rfl rfl s (wideGateNonneg6003 s)) rfl
    (wideChecked6003 s f) (wideBound6003 s)

#print axioms closed6003
end T22.Price.Wide
