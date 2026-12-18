import T22.FaceMarkedConclusion
import T22.FaceWideRun1965
import T22.RankWideProof1965
import T22.RefWideGate0
import T22.MomentWideBound1965

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid1965 : ∀ j, Piece.costs wideWitness1965 j = true := by decide +kernel
private theorem sum1965 : Piece.enough book1965 job1965 wideUnits1965 := by unfold Piece.enough;decide +kernel

theorem closed1965 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 1965) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup1965 h
  have f : Forced Y (Census.weak.row 1965) wideWord1965 := wideForced1965
  have hc : Endgame.Holds (Endgame.marking job1965.mesh Y) job1965.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book1965 job1965 wideBank1965 wideExtra1965 wideUnits1965 s hc wideRows1965
    paid1965 sum1965 costs1965 (Tight.scanned book1965 job1965 allowance1965 s wideRows1965 (by decide +kernel) scan1965)
    (Piece.gate_total job1965 rfl rfl s (wideGateNonneg1965 s)) rfl
    (wideChecked1965 s f) (wideBound1965 s)

#print axioms closed1965
end T22.Price.Wide
