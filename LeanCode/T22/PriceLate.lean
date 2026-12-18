import T22.PriceSide
import T22.PriceCalDone14997
import T22.RankCalAll

/-! The remaining nonempty branch obligations include no analytic
transport of completed orbits, angular or mesh localizers. -/
noncomputable section
namespace T22.Price
open Stages

structure Later (k : ℕ) : Prop where
  calibrated : Cal.Batch.Until k
  charts : ChartPass after_global after_charts
  cuts : ChartPass after_charts after_cuts
  deep : ChartPass after_cuts after_deep
  slices : ChartPass after_deep after_slices
  moments : Wide.Comparisons
  orbits : Wide.OrbitComparisons

theorem Later.finish {k : ℕ} (p : Later k) (h : Cal.Batch.Window k 16060)
    (m : ∀ u, T22.Weak.Model.Accurate u) : WeakCertificates :=
  let hp := Moment.Theta.Inserted.supports m
  ⟨Cal.Batch.all_calibrated Cal.bank (Cal.Batch.finish h p.calibrated),
    p.charts,p.cuts,p.deep,p.slices,
    Wide.moments hp p.moments, Wide.reference_cases hp p.orbits⟩

theorem later14997 (p : Later 14997) (m : ∀ u, T22.Weak.Model.Accurate u) :
    WeakCertificates :=
  p.finish Cal.Batch.complete14997 m

end T22.Price
