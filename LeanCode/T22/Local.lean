import T22.LocalReference
import T22.LocalStationary

/-! Local rigidity for the 22 point Thomson problem, assuming the local
matrix tests and the labelled polynomial comparison. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace

theorem comparison_rigidity {s : ℝ} {Y : Config} (hcrit : critical s)
    (hx : admissible (P s)) (hy : admissible Y)
    (hc : Certificate (P s)) (he : energy Y ≤ F s)
    (hU : energy Y ≤ 185.28753615) (hcomp : Comparison (P s) Y) :
    congruent Y (P s) :=
  reference_rigidity hcrit hx hy (stationary_P hcrit hx) hc he
    ((comparison_bound hx hy hcomp hU).trans (by norm_num))

end T22.Local
