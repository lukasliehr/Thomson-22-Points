import T22.PriceLate
import T22.PriceChartSorted
import T22.ChartFitAccurate

/-! The first remaining family needs only its packed score and ordered
tensor checks. Every rotation, orientation and interpolation bound is
supplied by the same checked proofs. -/
noncomputable section
namespace T22.Price
open Stages

def FirstCharts : Prop :=
  ∀ i < Census.weak.size, after_global.testBit i = true → after_charts.testBit i = false →
    ∃ (d : Chart.Detail) (addr : ℕ),
      d.valid (Census.weak.row i) addr = true ∧ Chart.Ordered d (Census.weak.row i)

structure Remaining (k : ℕ) : Prop where
  calibrated : Cal.Batch.Until k
  charts : FirstCharts
  cuts : ChartPass after_charts after_cuts
  deep : ChartPass after_cuts after_deep
  slices : ChartPass after_deep after_slices
  moments : Wide.Comparisons
  orbits : Wide.OrbitComparisons

theorem Remaining.cover {k : ℕ} (p : Remaining k) : Later k :=
  ⟨p.calibrated,fun i hi e f =>
    let ⟨_,_,hv,ho⟩ := p.charts i hi e f
    Chart.complete Chart.Fit.accurate hv ho,
    p.cuts,p.deep,p.slices,p.moments,p.orbits⟩

#print axioms Remaining.cover
end T22.Price
