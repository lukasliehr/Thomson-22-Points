import T22.FaceMarkedConclusion
import T22.FaceWideRun7128
import T22.RankWideProof7128
import T22.RefWideGate7
import T22.MomentWideBound7128

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7128 : ∀ j, Piece.costs wideWitness7128 j = true := by decide +kernel
private theorem sum7128 : Piece.enough book7128 job7128 wideUnits7128 := by unfold Piece.enough;decide +kernel

theorem closed7128 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7128) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7128 h
  have f : Forced Y (Census.weak.row 7128) wideWord7128 := wideForced7128
  have hc : Endgame.Holds (Endgame.marking job7128.mesh Y) job7128.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7128 job7128 wideBank7128 wideExtra7128 wideUnits7128 s hc wideRows7128
    paid7128 sum7128 costs7128 (Tight.scanned book7128 job7128 allowance7128 s wideRows7128 (by decide +kernel) scan7128)
    (Piece.gate_total job7128 rfl rfl s (wideGateNonneg7128 s)) rfl
    (wideChecked7128 s f) (wideBound7128 s)

#print axioms closed7128
end T22.Price.Wide
