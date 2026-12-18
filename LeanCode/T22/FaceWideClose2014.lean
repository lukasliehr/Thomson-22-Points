import T22.FaceMarkedConclusion
import T22.FaceWideRun2014
import T22.RankWideProof2014
import T22.RefWideGate3
import T22.MomentWideBound2014

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid2014 : ∀ j, Piece.costs wideWitness2014 j = true := by decide +kernel
private theorem sum2014 : Piece.enough book2014 job2014 wideUnits2014 := by unfold Piece.enough;decide +kernel

theorem closed2014 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 2014) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup2014 h
  have f : Forced Y (Census.weak.row 2014) wideWord2014 := wideForced2014
  have hc : Endgame.Holds (Endgame.marking job2014.mesh Y) job2014.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book2014 job2014 wideBank2014 wideExtra2014 wideUnits2014 s hc wideRows2014
    paid2014 sum2014 costs2014 (Tight.scanned book2014 job2014 allowance2014 s wideRows2014 (by decide +kernel) scan2014)
    (Piece.gate_total job2014 rfl rfl s (wideGateNonneg2014 s)) rfl
    (wideChecked2014 s f) (wideBound2014 s)

#print axioms closed2014
end T22.Price.Wide
