import T22.FaceMarkedConclusion
import T22.FaceWideRun338
import T22.RankWideProof338
import T22.RefWideGate1
import T22.MomentWideBound338

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid338 : ∀ j, Piece.costs wideWitness338 j = true := by decide +kernel
private theorem sum338 : Piece.enough book338 job338 wideUnits338 := by unfold Piece.enough;decide +kernel

theorem closed338 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 338) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup338 h
  have f : Forced Y (Census.weak.row 338) wideWord338 := wideForced338
  have hc : Endgame.Holds (Endgame.marking job338.mesh Y) job338.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book338 job338 wideBank338 wideExtra338 wideUnits338 s hc wideRows338
    paid338 sum338 costs338 (Tight.scanned book338 job338 allowance338 s wideRows338 (by decide +kernel) scan338)
    (Piece.gate_total job338 rfl rfl s (wideGateNonneg338 s)) rfl
    (wideChecked338 s f) (wideBound338 s)

#print axioms closed338
end T22.Price.Wide
