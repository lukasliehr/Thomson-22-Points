import T22.FaceMarkedConclusion
import T22.FaceWideRun7150
import T22.RankWideProof7150
import T22.RefWideGate8
import T22.MomentWideBound7150

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7150 : ∀ j, Piece.costs wideWitness7150 j = true := by decide +kernel
private theorem sum7150 : Piece.enough book7150 job7150 wideUnits7150 := by unfold Piece.enough;decide +kernel

theorem closed7150 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7150) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7150 h
  have f : Forced Y (Census.weak.row 7150) wideWord7150 := wideForced7150
  have hc : Endgame.Holds (Endgame.marking job7150.mesh Y) job7150.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7150 job7150 wideBank7150 wideExtra7150 wideUnits7150 s hc wideRows7150
    paid7150 sum7150 costs7150 (Tight.scanned book7150 job7150 allowance7150 s wideRows7150 (by decide +kernel) scan7150)
    (Piece.gate_total job7150 rfl rfl s (wideGateNonneg7150 s)) rfl
    (wideChecked7150 s f) (wideBound7150 s)

#print axioms closed7150
end T22.Price.Wide
