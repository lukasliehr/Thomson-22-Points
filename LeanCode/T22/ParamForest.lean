import T22.PriceChartStatus
import T22.PriceKernel

/-! Common interface for both types of cuts in the three conditional
forests. Both directions of an unordered pair have the same record. -/
noncomputable section
namespace T22.Price.Chart.Forest
open CAP Replay Rank.Labels
open Rank (Label)
open Rank.Star (Marking)

structure Limits where
  must : ℕ
  can : ℕ
  lo : ℕ
  hi : ℕ

def limit (q : ℕ) (i j : Label) (c : ℕ) : ℝ :=
  if edge q i j then (475+40*(c:ℝ))/1000 else (c:ℝ)/64-1

namespace Limits

def required (L : Limits) (i j : Label) : Bool := L.must.testBit (ij i j)
def allowed (L : Limits) (i j : Label) : Bool := L.can.testBit (ij i j)
def «begin» (L : Limits) (i j : Label) : ℕ := slot 8 L.lo (ij i j)
def stop (L : Limits) (i j : Label) : ℕ := slot 8 L.hi (ij i j)

def inside (L : Limits) (q : ℕ) (i j : Label) (t : ℝ) : Prop :=
  (L.begin i j = 0 ∨ limit q i j (L.begin i j) ≤ t) ∧
  (L.stop i j = 128 ∨ t ≤ limit q i j (L.stop i j))

def symmetric (L : Limits) : Prop :=
  (∀ i j, L.required i j = L.required j i) ∧
  (∀ i j, L.allowed i j = L.allowed j i) ∧
  (∀ i j, L.begin i j = L.begin j i) ∧
  (∀ i j, L.stop i j = L.stop j i)

def covers (L : Limits) (q : ℕ) (d : Cell) : Prop :=
  ∀ W, d.PossibleIn q W →
  (∀ i j, L.required i j = true → mark W i j = true) ∧
  (∀ i j, mark W i j = true → L.allowed i j = true) ∧
  (∀ i j, i ≠ j → ∀ t ∈ d.band i j, fits q W i j t → L.inside q i j t)

end Limits
end T22.Price.Chart.Forest
