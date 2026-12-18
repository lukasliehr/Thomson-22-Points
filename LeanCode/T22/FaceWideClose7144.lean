import T22.FaceMarkedConclusion
import T22.FaceWideRun7144
import T22.RankWideProof7144
import T22.RefWideGate8
import T22.MomentWideBound7144

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7144 : ∀ j, Piece.costs wideWitness7144 j = true := by decide +kernel
private theorem sum7144 : Piece.enough book7144 job7144 wideUnits7144 := by unfold Piece.enough;decide +kernel

theorem closed7144 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7144) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7144 h
  have f : Forced Y (Census.weak.row 7144) wideWord7144 := wideForced7144
  have hc : Endgame.Holds (Endgame.marking job7144.mesh Y) job7144.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7144 job7144 wideBank7144 wideExtra7144 wideUnits7144 s hc wideRows7144
    paid7144 sum7144 costs7144 (Tight.scanned book7144 job7144 allowance7144 s wideRows7144 (by decide +kernel) scan7144)
    (Piece.gate_total job7144 rfl rfl s (wideGateNonneg7144 s)) rfl
    (wideChecked7144 s f) (wideBound7144 s)

#print axioms closed7144
end T22.Price.Wide
