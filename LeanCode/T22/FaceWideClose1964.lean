import T22.FaceMarkedConclusion
import T22.FaceWideRun1964
import T22.RankWideProof1964
import T22.RefWideGate3
import T22.MomentWideBound1964

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid1964 : ∀ j, Piece.costs wideWitness1964 j = true := by decide +kernel
private theorem sum1964 : Piece.enough book1964 job1964 wideUnits1964 := by unfold Piece.enough;decide +kernel

theorem closed1964 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 1964) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup1964 h
  have f : Forced Y (Census.weak.row 1964) wideWord1964 := wideForced1964
  have hc : Endgame.Holds (Endgame.marking job1964.mesh Y) job1964.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book1964 job1964 wideBank1964 wideExtra1964 wideUnits1964 s hc wideRows1964
    paid1964 sum1964 costs1964 (Tight.scanned book1964 job1964 allowance1964 s wideRows1964 (by decide +kernel) scan1964)
    (Piece.gate_total job1964 rfl rfl s (wideGateNonneg1964 s)) rfl
    (wideChecked1964 s f) (wideBound1964 s)

#print axioms closed1964
end T22.Price.Wide
