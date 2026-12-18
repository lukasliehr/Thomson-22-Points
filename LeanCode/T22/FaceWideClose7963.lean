import T22.FaceMarkedConclusion
import T22.FaceWideRun7963
import T22.RankWideProof7963
import T22.RefWideGate8
import T22.MomentWideBound7963

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7963 : ∀ j, Piece.costs wideWitness7963 j = true := by decide +kernel
private theorem sum7963 : Piece.enough book7963 job7963 wideUnits7963 := by unfold Piece.enough;decide +kernel

theorem closed7963 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7963) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7963 h
  have f : Forced Y (Census.weak.row 7963) wideWord7963 := wideForced7963
  have hc : Endgame.Holds (Endgame.marking job7963.mesh Y) job7963.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7963 job7963 wideBank7963 wideExtra7963 wideUnits7963 s hc wideRows7963
    paid7963 sum7963 costs7963 (Tight.scanned book7963 job7963 allowance7963 s wideRows7963 (by decide +kernel) scan7963)
    (Piece.gate_total job7963 rfl rfl s (wideGateNonneg7963 s)) rfl
    (wideChecked7963 s f) (wideBound7963 s)

#print axioms closed7963
end T22.Price.Wide
