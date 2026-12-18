import T22.FaceMarkedConclusion
import T22.FaceWideRun7132
import T22.RankWideProof7132
import T22.RefWideGate8
import T22.MomentWideBound7132

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7132 : ∀ j, Piece.costs wideWitness7132 j = true := by decide +kernel
private theorem sum7132 : Piece.enough book7132 job7132 wideUnits7132 := by unfold Piece.enough;decide +kernel

theorem closed7132 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7132) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7132 h
  have f : Forced Y (Census.weak.row 7132) wideWord7132 := wideForced7132
  have hc : Endgame.Holds (Endgame.marking job7132.mesh Y) job7132.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7132 job7132 wideBank7132 wideExtra7132 wideUnits7132 s hc wideRows7132
    paid7132 sum7132 costs7132 (Tight.scanned book7132 job7132 allowance7132 s wideRows7132 (by decide +kernel) scan7132)
    (Piece.gate_total job7132 rfl rfl s (wideGateNonneg7132 s)) rfl
    (wideChecked7132 s f) (wideBound7132 s)

#print axioms closed7132
end T22.Price.Wide
