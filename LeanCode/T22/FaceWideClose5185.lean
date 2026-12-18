import T22.FaceMarkedConclusion
import T22.FaceWideRun5185
import T22.RankWideProof5185
import T22.RefWideGate4
import T22.MomentWideBound5185

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5185 : ∀ j, Piece.costs wideWitness5185 j = true := by decide +kernel
private theorem sum5185 : Piece.enough book5185 job5185 wideUnits5185 := by unfold Piece.enough;decide +kernel

theorem closed5185 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5185) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5185 h
  have f : Forced Y (Census.weak.row 5185) wideWord5185 := wideForced5185
  have hc : Endgame.Holds (Endgame.marking job5185.mesh Y) job5185.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5185 job5185 wideBank5185 wideExtra5185 wideUnits5185 s hc wideRows5185
    paid5185 sum5185 costs5185 (Tight.scanned book5185 job5185 allowance5185 s wideRows5185 (by decide +kernel) scan5185)
    (Piece.gate_total job5185 rfl rfl s (wideGateNonneg5185 s)) rfl
    (wideChecked5185 s f) (wideBound5185 s)

#print axioms closed5185
end T22.Price.Wide
