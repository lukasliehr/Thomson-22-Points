import T22.FaceMarkedConclusion
import T22.FaceWideRun9326
import T22.RankWideProof9326
import T22.RefWideGate9
import T22.MomentWideBound9326

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid9326 : ∀ j, Piece.costs wideWitness9326 j = true := by decide +kernel
private theorem sum9326 : Piece.enough book9326 job9326 wideUnits9326 := by unfold Piece.enough;decide +kernel

theorem closed9326 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 9326) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup9326 h
  have f : Forced Y (Census.weak.row 9326) wideWord9326 := wideForced9326
  have hc : Endgame.Holds (Endgame.marking job9326.mesh Y) job9326.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book9326 job9326 wideBank9326 wideExtra9326 wideUnits9326 s hc wideRows9326
    paid9326 sum9326 costs9326 (Tight.scanned book9326 job9326 allowance9326 s wideRows9326 (by decide +kernel) scan9326)
    (Piece.gate_total job9326 rfl rfl s (wideGateNonneg9326 s)) rfl
    (wideChecked9326 s f) (wideBound9326 s)

#print axioms closed9326
end T22.Price.Wide
