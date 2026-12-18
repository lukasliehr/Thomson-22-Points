import T22.FaceMarkedConclusion
import T22.FaceWideRun257
import T22.RankWideProof257
import T22.RefWideGate1
import T22.MomentWideBound257

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid257 : ∀ j, Piece.costs wideWitness257 j = true := by decide +kernel
private theorem sum257 : Piece.enough book257 job257 wideUnits257 := by unfold Piece.enough;decide +kernel

theorem closed257 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 257) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup257 h
  have f : Forced Y (Census.weak.row 257) wideWord257 := wideForced257
  have hc : Endgame.Holds (Endgame.marking job257.mesh Y) job257.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book257 job257 wideBank257 wideExtra257 wideUnits257 s hc wideRows257
    paid257 sum257 costs257 (Tight.scanned book257 job257 allowance257 s wideRows257 (by decide +kernel) scan257)
    (Piece.gate_total job257 rfl rfl s (wideGateNonneg257 s)) rfl
    (wideChecked257 s f) (wideBound257 s)

#print axioms closed257
end T22.Price.Wide
