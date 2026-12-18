import T22.FaceMarkedConclusion
import T22.FaceWideRun14104
import T22.RankWideProof14104
import T22.RefWideGate12
import T22.MomentWideBound14104

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14104 : ∀ j, Piece.costs wideWitness14104 j = true := by decide +kernel
private theorem sum14104 : Piece.enough book14104 job14104 wideUnits14104 := by unfold Piece.enough;decide +kernel

theorem closed14104 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14104) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14104 h
  have f : Forced Y (Census.weak.row 14104) wideWord14104 := wideForced14104
  have hc : Endgame.Holds (Endgame.marking job14104.mesh Y) job14104.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14104 job14104 wideBank14104 wideExtra14104 wideUnits14104 s hc wideRows14104
    paid14104 sum14104 costs14104 (Tight.scanned book14104 job14104 allowance14104 s wideRows14104 (by decide +kernel) scan14104)
    (Piece.gate_total job14104 rfl rfl s (wideGateNonneg14104 s)) rfl
    (wideChecked14104 s f) (wideBound14104 s)

#print axioms closed14104
end T22.Price.Wide
