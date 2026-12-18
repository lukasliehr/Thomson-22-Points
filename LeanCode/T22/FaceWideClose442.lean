import T22.FaceMarkedConclusion
import T22.FaceWideRun442
import T22.RankWideProof442
import T22.RefWideGate2
import T22.MomentWideBound442

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid442 : ∀ j, Piece.costs wideWitness442 j = true := by decide +kernel
private theorem sum442 : Piece.enough book442 job442 wideUnits442 := by unfold Piece.enough;decide +kernel

theorem closed442 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 442) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup442 h
  have f : Forced Y (Census.weak.row 442) wideWord442 := wideForced442
  have hc : Endgame.Holds (Endgame.marking job442.mesh Y) job442.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book442 job442 wideBank442 wideExtra442 wideUnits442 s hc wideRows442
    paid442 sum442 costs442 (Tight.scanned book442 job442 allowance442 s wideRows442 (by decide +kernel) scan442)
    (Piece.gate_total job442 rfl rfl s (wideGateNonneg442 s)) rfl
    (wideChecked442 s f) (wideBound442 s)

#print axioms closed442
end T22.Price.Wide
