import T22.FaceMarkedConclusion
import T22.FaceWideRun7148
import T22.RankWideProof7148
import T22.RefWideGate0
import T22.MomentWideBound7148

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7148 : ∀ j, Piece.costs wideWitness7148 j = true := by decide +kernel
private theorem sum7148 : Piece.enough book7148 job7148 wideUnits7148 := by unfold Piece.enough;decide +kernel

theorem closed7148 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7148) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7148 h
  have f : Forced Y (Census.weak.row 7148) wideWord7148 := wideForced7148
  have hc : Endgame.Holds (Endgame.marking job7148.mesh Y) job7148.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7148 job7148 wideBank7148 wideExtra7148 wideUnits7148 s hc wideRows7148
    paid7148 sum7148 costs7148 (Tight.scanned book7148 job7148 allowance7148 s wideRows7148 (by decide +kernel) scan7148)
    (Piece.gate_total job7148 rfl rfl s (wideGateNonneg7148 s)) rfl
    (wideChecked7148 s f) (wideBound7148 s)

#print axioms closed7148
end T22.Price.Wide
