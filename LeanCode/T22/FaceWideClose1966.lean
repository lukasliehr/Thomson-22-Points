import T22.FaceMarkedConclusion
import T22.FaceWideRun1966
import T22.RankWideProof1966
import T22.RefWideGate3
import T22.MomentWideBound1966

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid1966 : ∀ j, Piece.costs wideWitness1966 j = true := by decide +kernel
private theorem sum1966 : Piece.enough book1966 job1966 wideUnits1966 := by unfold Piece.enough;decide +kernel

theorem closed1966 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 1966) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup1966 h
  have f : Forced Y (Census.weak.row 1966) wideWord1966 := wideForced1966
  have hc : Endgame.Holds (Endgame.marking job1966.mesh Y) job1966.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book1966 job1966 wideBank1966 wideExtra1966 wideUnits1966 s hc wideRows1966
    paid1966 sum1966 costs1966 (Tight.scanned book1966 job1966 allowance1966 s wideRows1966 (by decide +kernel) scan1966)
    (Piece.gate_total job1966 rfl rfl s (wideGateNonneg1966 s)) rfl
    (wideChecked1966 s f) (wideBound1966 s)

#print axioms closed1966
end T22.Price.Wide
