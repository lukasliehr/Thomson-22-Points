import T22.FaceMarkedConclusion
import T22.FaceWideRun452
import T22.RankWideProof452
import T22.RefWideGate2
import T22.MomentWideBound452

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid452 : ∀ j, Piece.costs wideWitness452 j = true := by decide +kernel
private theorem sum452 : Piece.enough book452 job452 wideUnits452 := by unfold Piece.enough;decide +kernel

theorem closed452 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 452) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup452 h
  have f : Forced Y (Census.weak.row 452) wideWord452 := wideForced452
  have hc : Endgame.Holds (Endgame.marking job452.mesh Y) job452.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book452 job452 wideBank452 wideExtra452 wideUnits452 s hc wideRows452
    paid452 sum452 costs452 (Tight.scanned book452 job452 allowance452 s wideRows452 (by decide +kernel) scan452)
    (Piece.gate_total job452 rfl rfl s (wideGateNonneg452 s)) rfl
    (wideChecked452 s f) (wideBound452 s)

#print axioms closed452
end T22.Price.Wide
