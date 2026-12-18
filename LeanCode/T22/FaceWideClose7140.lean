import T22.FaceMarkedConclusion
import T22.FaceWideRun7140
import T22.RankWideProof7140
import T22.RefWideGate8
import T22.MomentWideBound7140

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7140 : ∀ j, Piece.costs wideWitness7140 j = true := by decide +kernel
private theorem sum7140 : Piece.enough book7140 job7140 wideUnits7140 := by unfold Piece.enough;decide +kernel

theorem closed7140 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7140) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7140 h
  have f : Forced Y (Census.weak.row 7140) wideWord7140 := wideForced7140
  have hc : Endgame.Holds (Endgame.marking job7140.mesh Y) job7140.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7140 job7140 wideBank7140 wideExtra7140 wideUnits7140 s hc wideRows7140
    paid7140 sum7140 costs7140 (Tight.scanned book7140 job7140 allowance7140 s wideRows7140 (by decide +kernel) scan7140)
    (Piece.gate_total job7140 rfl rfl s (wideGateNonneg7140 s)) rfl
    (wideChecked7140 s f) (wideBound7140 s)

#print axioms closed7140
end T22.Price.Wide
