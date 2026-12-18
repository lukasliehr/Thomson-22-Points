import T22.FaceMarkedConclusion
import T22.FaceWideRun7134
import T22.RankWideProof7134
import T22.RefWideGate8
import T22.MomentWideBound7134

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7134 : ∀ j, Piece.costs wideWitness7134 j = true := by decide +kernel
private theorem sum7134 : Piece.enough book7134 job7134 wideUnits7134 := by unfold Piece.enough;decide +kernel

theorem closed7134 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7134) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7134 h
  have f : Forced Y (Census.weak.row 7134) wideWord7134 := wideForced7134
  have hc : Endgame.Holds (Endgame.marking job7134.mesh Y) job7134.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7134 job7134 wideBank7134 wideExtra7134 wideUnits7134 s hc wideRows7134
    paid7134 sum7134 costs7134 (Tight.scanned book7134 job7134 allowance7134 s wideRows7134 (by decide +kernel) scan7134)
    (Piece.gate_total job7134 rfl rfl s (wideGateNonneg7134 s)) rfl
    (wideChecked7134 s f) (wideBound7134 s)

#print axioms closed7134
end T22.Price.Wide
