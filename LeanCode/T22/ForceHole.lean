import T22.ForceHoleAggregate
import T22.ForceHoleProof

/-! C08, every direction has a charge with product above .817. -/
namespace T22.Force
open scoped RealInnerProductSpace

theorem hole {Y : Config} (hy : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ 185.28753615)
    (x : V) (hx : ‖x‖ = 1) (h : ∀ i, ⟪x,Y i⟫ ≤ 0.817) :
    185.2887219475 < energy Y :=
  ForceHole.aggregate hy hs (cap hy hs hu) hx h ForceHole.boundTwo ForceHole.boundThree

theorem cover {Y : Config} (hy : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) : Drawing.Cover Y :=
  fun x hx => Classical.byContradiction fun e =>
    (not_lt.mpr (hu.trans (by norm_num : (185.28753615:ℝ) ≤ 185.2887219475)))
      (hole hy hs hu x hx fun i => le_of_not_gt fun h => e ⟨i,h⟩)

end T22.Force
#print axioms T22.Force.cover
