import T22.FaceMarkedConclusion
import T22.FaceWideRun6018
import T22.RankWideProof6018
import T22.RefWideGate6
import T22.MomentWideBound6018

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6018 : ∀ j, Piece.costs wideWitness6018 j = true := by decide +kernel
private theorem sum6018 : Piece.enough book6018 job6018 wideUnits6018 := by unfold Piece.enough;decide +kernel

theorem closed6018 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6018) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6018 h
  have f : Forced Y (Census.weak.row 6018) wideWord6018 := wideForced6018
  have hc : Endgame.Holds (Endgame.marking job6018.mesh Y) job6018.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6018 job6018 wideBank6018 wideExtra6018 wideUnits6018 s hc wideRows6018
    paid6018 sum6018 costs6018 (Tight.scanned book6018 job6018 allowance6018 s wideRows6018 (by decide +kernel) scan6018)
    (Piece.gate_total job6018 rfl rfl s (wideGateNonneg6018 s)) rfl
    (wideChecked6018 s f) (wideBound6018 s)

#print axioms closed6018
end T22.Price.Wide
