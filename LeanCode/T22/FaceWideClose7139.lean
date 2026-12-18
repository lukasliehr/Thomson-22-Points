import T22.FaceMarkedConclusion
import T22.FaceWideRun7139
import T22.RankWideProof7139
import T22.RefWideGate8
import T22.MomentWideBound7139

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7139 : ∀ j, Piece.costs wideWitness7139 j = true := by decide +kernel
private theorem sum7139 : Piece.enough book7139 job7139 wideUnits7139 := by unfold Piece.enough;decide +kernel

theorem closed7139 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7139) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7139 h
  have f : Forced Y (Census.weak.row 7139) wideWord7139 := wideForced7139
  have hc : Endgame.Holds (Endgame.marking job7139.mesh Y) job7139.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7139 job7139 wideBank7139 wideExtra7139 wideUnits7139 s hc wideRows7139
    paid7139 sum7139 costs7139 (Tight.scanned book7139 job7139 allowance7139 s wideRows7139 (by decide +kernel) scan7139)
    (Piece.gate_total job7139 rfl rfl s (wideGateNonneg7139 s)) rfl
    (wideChecked7139 s f) (wideBound7139 s)

#print axioms closed7139
end T22.Price.Wide
