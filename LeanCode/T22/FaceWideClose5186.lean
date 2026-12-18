import T22.FaceMarkedConclusion
import T22.FaceWideRun5186
import T22.RankWideProof5186
import T22.RefWideGate5
import T22.MomentWideBound5186

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5186 : ∀ j, Piece.costs wideWitness5186 j = true := by decide +kernel
private theorem sum5186 : Piece.enough book5186 job5186 wideUnits5186 := by unfold Piece.enough;decide +kernel

theorem closed5186 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5186) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5186 h
  have f : Forced Y (Census.weak.row 5186) wideWord5186 := wideForced5186
  have hc : Endgame.Holds (Endgame.marking job5186.mesh Y) job5186.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5186 job5186 wideBank5186 wideExtra5186 wideUnits5186 s hc wideRows5186
    paid5186 sum5186 costs5186 (Tight.scanned book5186 job5186 allowance5186 s wideRows5186 (by decide +kernel) scan5186)
    (Piece.gate_total job5186 rfl rfl s (wideGateNonneg5186 s)) rfl
    (wideChecked5186 s f) (wideBound5186 s)

#print axioms closed5186
end T22.Price.Wide
