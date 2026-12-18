import T22.FaceMarkedConclusion
import T22.FaceWideRun5190
import T22.RankWideProof5190
import T22.RefWideGate5
import T22.MomentWideBound5190

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5190 : ∀ j, Piece.costs wideWitness5190 j = true := by decide +kernel
private theorem sum5190 : Piece.enough book5190 job5190 wideUnits5190 := by unfold Piece.enough;decide +kernel

theorem closed5190 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5190) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5190 h
  have f : Forced Y (Census.weak.row 5190) wideWord5190 := wideForced5190
  have hc : Endgame.Holds (Endgame.marking job5190.mesh Y) job5190.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5190 job5190 wideBank5190 wideExtra5190 wideUnits5190 s hc wideRows5190
    paid5190 sum5190 costs5190 (Tight.scanned book5190 job5190 allowance5190 s wideRows5190 (by decide +kernel) scan5190)
    (Piece.gate_total job5190 rfl rfl s (wideGateNonneg5190 s)) rfl
    (wideChecked5190 s f) (wideBound5190 s)

#print axioms closed5190
end T22.Price.Wide
