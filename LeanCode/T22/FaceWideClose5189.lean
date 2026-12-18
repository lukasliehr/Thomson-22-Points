import T22.FaceMarkedConclusion
import T22.FaceWideRun5189
import T22.RankWideProof5189
import T22.RefWideGate5
import T22.MomentWideBound5189

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5189 : ∀ j, Piece.costs wideWitness5189 j = true := by decide +kernel
private theorem sum5189 : Piece.enough book5189 job5189 wideUnits5189 := by unfold Piece.enough;decide +kernel

theorem closed5189 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5189) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5189 h
  have f : Forced Y (Census.weak.row 5189) wideWord5189 := wideForced5189
  have hc : Endgame.Holds (Endgame.marking job5189.mesh Y) job5189.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5189 job5189 wideBank5189 wideExtra5189 wideUnits5189 s hc wideRows5189
    paid5189 sum5189 costs5189 (Tight.scanned book5189 job5189 allowance5189 s wideRows5189 (by decide +kernel) scan5189)
    (Piece.gate_total job5189 rfl rfl s (wideGateNonneg5189 s)) rfl
    (wideChecked5189 s f) (wideBound5189 s)

#print axioms closed5189
end T22.Price.Wide
