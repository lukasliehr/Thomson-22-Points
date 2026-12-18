import T22.FaceMarkedConclusion
import T22.FaceWideRun258
import T22.RankWideProof258
import T22.RefWideGate1
import T22.MomentWideBound258

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid258 : ∀ j, Piece.costs wideWitness258 j = true := by decide +kernel
private theorem sum258 : Piece.enough book258 job258 wideUnits258 := by unfold Piece.enough;decide +kernel

theorem closed258 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 258) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup258 h
  have f : Forced Y (Census.weak.row 258) wideWord258 := wideForced258
  have hc : Endgame.Holds (Endgame.marking job258.mesh Y) job258.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book258 job258 wideBank258 wideExtra258 wideUnits258 s hc wideRows258
    paid258 sum258 costs258 (Tight.scanned book258 job258 allowance258 s wideRows258 (by decide +kernel) scan258)
    (Piece.gate_total job258 rfl rfl s (wideGateNonneg258 s)) rfl
    (wideChecked258 s f) (wideBound258 s)

#print axioms closed258
end T22.Price.Wide
