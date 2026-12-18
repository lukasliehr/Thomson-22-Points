import T22.PregraphFull
import T22.PregraphBound
import T22.ParamDegree7

/-! The estimate concerns the completed triangulation. Every angular
and stationary comparison has already been checked on its full domain. -/
noncomputable section
namespace T22.Drawing
variable {Y : Config} {T : Atlas} {q : ℕ}

theorem mesh_extremes (h : Census.State Y q) (he : Eligible T q)
    (hc : Certified Y T q) (hb : Budget Y T) (sg : Signed Y T) :
    T.fours + (Finset.univ.filter (fun i => T.degree i = 7)).card ≤ 3 :=
  have self : Census.Iso q q (Equiv.refl _) := fun _ _ => rfl
  Pregraph.bound Pregraph.full he hc h (Price.fan he sg self) (degree7 h he hc hb sg)

#print axioms mesh_extremes
end T22.Drawing
