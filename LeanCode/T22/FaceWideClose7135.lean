import T22.FaceMarkedConclusion
import T22.FaceWideRun7135
import T22.RankWideProof7135
import T22.RefWideGate8
import T22.MomentWideBound7135

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7135 : ∀ j, Piece.costs wideWitness7135 j = true := by decide +kernel
private theorem sum7135 : Piece.enough book7135 job7135 wideUnits7135 := by unfold Piece.enough;decide +kernel

theorem closed7135 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7135) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7135 h
  have f : Forced Y (Census.weak.row 7135) wideWord7135 := wideForced7135
  have hc : Endgame.Holds (Endgame.marking job7135.mesh Y) job7135.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7135 job7135 wideBank7135 wideExtra7135 wideUnits7135 s hc wideRows7135
    paid7135 sum7135 costs7135 (Tight.scanned book7135 job7135 allowance7135 s wideRows7135 (by decide +kernel) scan7135)
    (Piece.gate_total job7135 rfl rfl s (wideGateNonneg7135 s)) rfl
    (wideChecked7135 s f) (wideBound7135 s)

#print axioms closed7135
end T22.Price.Wide
