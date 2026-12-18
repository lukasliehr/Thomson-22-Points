import T22.DirectBid

/-! A single shared inequality for each of the 224 allowed pair
types. These inequalities are independent of the graph stream. -/
noncomputable section
namespace T22.Rank.Direct
open Finset CAP Labels
open scoped RealInnerProductSpace

def coreDot (e i : ℕ) (t : ℝ) :=
  ∑ r ∈ range 16, Aug.h (min i 3) r * Scalar.phi e t r

def norm2 (i : ℕ) :=
  (∑ r ∈ range 16, Aug.h (min i 3) r ^ 2) +
  (∑ r ∈ range 4, Aug.h (min i 3) (16+r) ^ 2) +
  ∑ r ∈ range 4, ∑ k ∈ range 5, Aug.y (min i 3) k r ^ 2

def power (i j r : ℕ) (t : ℝ) :=
  ∑ k ∈ range 5, Aug.y (min i 3) k r * Aug.y (min j 3) k r * leg (k+1) t

def fee (e i j : ℕ) (t : ℝ) :=
  2 * (coreDot e i t + coreDot e j t) + (norm2 i + norm2 j) / 21 +
    ∑ r ∈ range 4, 2 * power i j r t

def amount (v : Scalar.Kind) (t : ℝ) : ℝ :=
  Scalar.fixed.original v (Scalar.Kind.arg v.e t) - fee v.e v.i v.j t

def Envelope : Prop :=
  ∀ v : Scalar.Kind, v.valid → ∀ t : ℝ, v.contains t → ∀ z : ℕ, z < 2^32 →
    ∀ pos : ℕ, pos < 1024 →
    ((Bank.bid z (slot 144 (Bank.select v.key) pos) : ℝ) - Bank.offset) / 2^38 ≤
      250 * amount v t - t^2 + 2 * (((z:ℝ) - Bin.biasZ)/2^24 * t)

end T22.Rank.Direct
