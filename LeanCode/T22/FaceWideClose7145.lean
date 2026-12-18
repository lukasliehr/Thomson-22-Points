import T22.FaceMarkedConclusion
import T22.FaceWideRun7145
import T22.RankWideProof7145
import T22.RefWideGate8
import T22.MomentWideBound7145

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7145 : ∀ j, Piece.costs wideWitness7145 j = true := by decide +kernel
private theorem sum7145 : Piece.enough book7145 job7145 wideUnits7145 := by unfold Piece.enough;decide +kernel

theorem closed7145 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7145) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7145 h
  have f : Forced Y (Census.weak.row 7145) wideWord7145 := wideForced7145
  have hc : Endgame.Holds (Endgame.marking job7145.mesh Y) job7145.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7145 job7145 wideBank7145 wideExtra7145 wideUnits7145 s hc wideRows7145
    paid7145 sum7145 costs7145 (Tight.scanned book7145 job7145 allowance7145 s wideRows7145 (by decide +kernel) scan7145)
    (Piece.gate_total job7145 rfl rfl s (wideGateNonneg7145 s)) rfl
    (wideChecked7145 s f) (wideBound7145 s)

#print axioms closed7145
end T22.Price.Wide
