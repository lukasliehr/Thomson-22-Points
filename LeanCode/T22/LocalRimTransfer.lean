import T22.RankMarkedSegment
import T22.MomentLocalizers

/-! Split face coordinates. The entries pay the same low-degree shell
transfer once per lost neighbor and twice per inserted edge. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Finset Rank.Labels
open scoped RealInnerProductSpace

def split (Y : Config) (i j k : Label) : Option (Fin 3) :=
  if ⟪Y i,Y j⟫ < 0.475 then some 0
  else if ⟪Y i,Y k⟫ < 0.475 then some 1
  else if ⟪Y j,Y k⟫ < 0.475 then some 2 else none

def triple (w : ℕ) (Y : Config) (i j k : Label) : Vector3 :=
  ![(segment w i j).coord ⟪Y i,Y j⟫, (segment w i k).coord ⟪Y i,Y k⟫,
    (segment w j k).coord ⟪Y j,Y k⟫]

structure Transfer where
  lost : Label → Label → ℕ
  inserted : Label → Label → ℕ

namespace Transfer

def value (v : ℕ) (u : ℝ) :=
  ∑ d ∈ range 5, ((Factory.signed 96 v d : ℝ) / 2^48) * u^d

def atEdge (T : Transfer) (i j : Label) (v : ℝ) (seen : ℕ) (weak : Bool) : ℝ :=
  if weak then 2 * value (T.inserted i j) v else seen * value (T.lost i j) v

def price (T : Transfer) (w : ℕ) (Y : Config) (q : ℕ) (i j : Label) : ℝ :=
  if edge q i j then
    T.atEdge i j ((segment w i j).coord ⟪Y i,Y j⟫) (Price.lost q (Price.actual Y q) i j)
      (decide (⟪Y i,Y j⟫ < 0.475))
  else 0

end Transfer
end T22.Labelled.Seal.Marked
