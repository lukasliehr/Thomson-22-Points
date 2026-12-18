import T22.FaceMarkedConclusion
import T22.FaceWideRun7044
import T22.RankWideProof7044
import T22.RefWideGate7
import T22.MomentWideBound7044

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7044 : ∀ j, Piece.costs wideWitness7044 j = true := by decide +kernel
private theorem sum7044 : Piece.enough book7044 job7044 wideUnits7044 := by unfold Piece.enough;decide +kernel

theorem closed7044 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7044) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7044 h
  have f : Forced Y (Census.weak.row 7044) wideWord7044 := wideForced7044
  have hc : Endgame.Holds (Endgame.marking job7044.mesh Y) job7044.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7044 job7044 wideBank7044 wideExtra7044 wideUnits7044 s hc wideRows7044
    paid7044 sum7044 costs7044 (Tight.scanned book7044 job7044 allowance7044 s wideRows7044 (by decide +kernel) scan7044)
    (Piece.gate_total job7044 rfl rfl s (wideGateNonneg7044 s)) rfl
    (wideChecked7044 s f) (wideBound7044 s)

#print axioms closed7044
end T22.Price.Wide
