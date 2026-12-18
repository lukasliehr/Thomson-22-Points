import T22.PregraphOrder
import T22.PriceTrig
import T22.PriceChartStatus

/-! Distinguish adjacency in the completed triangulation from the
contact bits. On an inserted edge the signed angular term is summed
with the matching opposite face before using Delaunay. -/
noncomputable section
namespace T22.Pregraph.Data
variable (D : Data)

def phase (x y w : Side) :=
  bit x * bit y * bit w * (scale D.sector * Strong.angle x.t y.t w.t -
    scale D.weak * (if x.t < 0.475 then (0.475-x.t)/0.14 else 0) * Price.Chart.turn x.t y.t w.t)

def comp (x y w : Side) :=
  D.slack x y w + (D.phase x y w + D.phase y x w + D.phase w x y)

structure Checked : Prop where
  p0 : ∀ u v t, D.Compare ⟨false,u⟩ ⟨false,v⟩ ⟨false,t⟩
  p1 : ∀ u v t, D.Compare ⟨false,u⟩ ⟨false,v⟩ ⟨true,t⟩
  p2 : ∀ u v t, D.Compare ⟨true,u⟩ ⟨true,v⟩ ⟨false,t⟩
  strong : ∀ u v t, u ∈ Price.Chart.box false false → v ∈ Price.Chart.box false false →
    t ∈ Price.Chart.box false false → 0 ≤ 1+2*u*v*t-u^2-v^2-t^2 → 0 ≤ D.comp ⟨true,u⟩ ⟨true,v⟩ ⟨true,t⟩
  rim : ∀ u v t, u ∈ Price.Chart.box true false → u < 0.475 → v ∈ Price.Chart.box false true →
    t ∈ Price.Chart.box false true → 0 ≤ 1+2*u*v*t-u^2-v^2-t^2 → 0 ≤ D.comp ⟨true,u⟩ ⟨true,v⟩ ⟨true,t⟩

end T22.Pregraph.Data
