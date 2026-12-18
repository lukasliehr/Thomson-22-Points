import T22.PriceChartBook

/-! Keep separate endpoints for the calibrated suffix and the
ordered chart prefix. Previously verified entries are not inputs. -/
noncomputable section
namespace T22.Price
open Stages

structure Pending (k c : ℕ) : Prop where
  calibrated : Cal.Batch.Until k
  charts : Chart.Book.From c
  cuts : ChartPass after_charts after_cuts
  deep : ChartPass after_cuts after_deep
  slices : ChartPass after_deep after_slices
  moments : Wide.Comparisons
  orbits : Wide.OrbitComparisons

theorem Pending.rest {k c : ℕ} (h : Pending k c) (s : Chart.Book.Window 0 c) : Remaining k :=
  ⟨h.calibrated, Chart.Book.settle s h.charts, h.cuts, h.deep, h.slices, h.moments, h.orbits⟩

end T22.Price
