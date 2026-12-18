import T22.FaceMarkedConclusion
import T22.FaceWideRun7149
import T22.RankWideProof7149
import T22.RefWideGate0
import T22.MomentWideBound7149

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7149 : ∀ j, Piece.costs wideWitness7149 j = true := by decide +kernel
private theorem sum7149 : Piece.enough book7149 job7149 wideUnits7149 := by unfold Piece.enough;decide +kernel

theorem closed7149 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7149) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7149 h
  have f : Forced Y (Census.weak.row 7149) wideWord7149 := wideForced7149
  have hc : Endgame.Holds (Endgame.marking job7149.mesh Y) job7149.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7149 job7149 wideBank7149 wideExtra7149 wideUnits7149 s hc wideRows7149
    paid7149 sum7149 costs7149 (Tight.scanned book7149 job7149 allowance7149 s wideRows7149 (by decide +kernel) scan7149)
    (Piece.gate_total job7149 rfl rfl s (wideGateNonneg7149 s)) rfl
    (wideChecked7149 s f) (wideBound7149 s)

#print axioms closed7149
end T22.Price.Wide
