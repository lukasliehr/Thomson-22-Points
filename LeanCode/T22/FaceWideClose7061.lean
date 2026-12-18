import T22.FaceMarkedConclusion
import T22.FaceWideRun7061
import T22.RankWideProof7061
import T22.RefWideGate7
import T22.MomentWideBound7061

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7061 : ∀ j, Piece.costs wideWitness7061 j = true := by decide +kernel
private theorem sum7061 : Piece.enough book7061 job7061 wideUnits7061 := by unfold Piece.enough;decide +kernel

theorem closed7061 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7061) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7061 h
  have f : Forced Y (Census.weak.row 7061) wideWord7061 := wideForced7061
  have hc : Endgame.Holds (Endgame.marking job7061.mesh Y) job7061.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7061 job7061 wideBank7061 wideExtra7061 wideUnits7061 s hc wideRows7061
    paid7061 sum7061 costs7061 (Tight.scanned book7061 job7061 allowance7061 s wideRows7061 (by decide +kernel) scan7061)
    (Piece.gate_total job7061 rfl rfl s (wideGateNonneg7061 s)) rfl
    (wideChecked7061 s f) (wideBound7061 s)

#print axioms closed7061
end T22.Price.Wide
