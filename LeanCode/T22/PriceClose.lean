import T22.LeanCalChart
import T22.LeanCalWide
import T22.PriceCut0Index16060
import T22.PriceCut1Index16060
import T22.PriceCut2Index16060
import T22.PriceCapStage

/-! Combine the checked chart and cut forests with the certified
terminal comparisons on the surviving labelled meshes. -/
noncomputable section
namespace T22.Price.Chart.Cap

theorem completed (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r))
    (three : Census.Three.ThreeBound Y) (he : MeshGate.Eligible 3 q)
    (hh : (∑ i, (actual Y q i).card) ≤ 10) : ceiling < energy Y :=
  Cal.Compact.closeGraph Cal.Compact.charts
    Forest.Ledger.cutsThrough16060 Forest.Ledger.deepThrough16060
    Forest.Ledger.slicesThrough16060 Y q hy hb hf hn hm hd three he hh

end T22.Price.Chart.Cap
#print axioms T22.Price.Chart.Cap.completed
