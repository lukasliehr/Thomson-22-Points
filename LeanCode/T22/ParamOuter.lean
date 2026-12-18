import T22.PriceScene

/-! The scalar part of the chart test covers every allowed nonedge key. -/
namespace T22.Price.Chart
open Rank.Labels

def Outer (q : ℕ) (p : Plan) : Prop :=
  ∀ i j, i < j → edge q i j = false → ∀ z : Price.TypeKey, z.allowed q i j →
    ∀ t ∈ Set.Icc z.lower z.upper,
      p.subsidy q i j t ≤ 2 * (chargeAt p i j t -
        Price.correction p.sheet.prices i j z - p.sheet.pairLo i j)

end T22.Price.Chart
