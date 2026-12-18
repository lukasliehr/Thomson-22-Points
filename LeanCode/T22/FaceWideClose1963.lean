import T22.FaceMarkedConclusion
import T22.FaceWideRun1963
import T22.RankWideProof1963
import T22.RefWideGate3
import T22.MomentWideBound1963

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid1963 : ∀ j, Piece.costs wideWitness1963 j = true := by decide +kernel
private theorem sum1963 : Piece.enough book1963 job1963 wideUnits1963 := by unfold Piece.enough;decide +kernel

theorem closed1963 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 1963) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup1963 h
  have f : Forced Y (Census.weak.row 1963) wideWord1963 := wideForced1963
  have hc : Endgame.Holds (Endgame.marking job1963.mesh Y) job1963.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book1963 job1963 wideBank1963 wideExtra1963 wideUnits1963 s hc wideRows1963
    paid1963 sum1963 costs1963 (Tight.scanned book1963 job1963 allowance1963 s wideRows1963 (by decide +kernel) scan1963)
    (Piece.gate_total job1963 rfl rfl s (wideGateNonneg1963 s)) rfl
    (wideChecked1963 s f) (wideBound1963 s)

#print axioms closed1963
end T22.Price.Wide
