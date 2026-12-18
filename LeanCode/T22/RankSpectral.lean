import T22.RankHarmonic

/-! From the four local triple inequalities to the single global spectral bound.
The four losses are already charged by Scalar.Input.shareValue. -/
noncomputable section
namespace T22.Rank.TripleSum
open Finset Labels Scalar
open scoped RealInnerProductSpace

def budget (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  ‖Y i - Y j‖⁻¹ - 2 * radial Y i j - rootPair (adjustedRoot q Y) i j

def allocation (q : ℕ) (Y : Config) (i j k : Label) : ℝ :=
  let e := (edge q i j).toNat
  let r := (edge q i k).toNat + (edge q j k).toNat
  budget q Y i j / 20 + fixed.shareValue e r (Kind.arg e ⟪Y i,Y j⟫)

variable {q : ℕ} {Y : Config} {i j : Label}

theorem deg_eq (hm : ValidCounts q) (i j : Label) :
    degree q i + degree q j = ((kind q i j).i + (kind q i j).j) + 8 :=
  have h1 := hm.deg i
  have h2 := hm.deg j
  by simp only [kind]; omega

theorem allocation_sum (hm : ValidCounts q) (Y : Config) (hij : i < j) :
    shareSum (allocation q Y) i j = budget q Y i j - origin q Y i j :=
  let e := (edge q i j).toNat
  let x := Kind.arg e ⟪Y i,Y j⟫
  have eq := incidence q hij.ne (fun r => budget q Y i j / 20 + fixed.shareValue e r x)
  by
    refine eq.trans ?_
    simp only [deg_eq hm, Nat.cast_add, Nat.cast_ofNat, origin, Input.original,
      show (kind q i j).e = e from rfl, show (kind q i j).c = common q i j from rfl, x, e]
    ring

/-- Pointwise certificate obligation, with all data and normalizations fixed.
Products are those of the given realization. The three-edge case permits a
weak side. Each edge count therefore needs a single symmetric test. -/
def Four (q : ℕ) (Y : Config) : Prop :=
  ∀ i j k, i < j → j < k →
    (C₀:ℝ) / 2^49 + rootMixed (adjustedRoot q Y) i j k ≤ shares (allocation q Y) i j k

theorem allocation_total (hm : ValidCounts q) (Y : Config) :
    triples (shares (allocation q Y)) = energy Y - 2 * pairs (radial Y) -
      pairs (rootPair (adjustedRoot q Y)) - pairs (origin q Y) :=
  calc
    _ = pairs (shareSum (allocation q Y)) := (share_identity _).symm
    _ = pairs (fun i j => budget q Y i j - origin q Y i j) :=
      pairs_congr fun _ _ hij => allocation_sum hm Y hij
    _ = _ := by
      simp only [budget, pairs_sub, pairs_scale]
      rfl

theorem spectral (hy : admissible Y) (hs : Stationary Y) (hm : ValidCounts q)
    (ht : Four q Y) (U : ℝ) : Scalar.Spectral Y q U :=
  have he := triples_mono (f := fun i j k => (C₀:ℝ) / 2^49 +
      rootMixed (adjustedRoot q Y) i j k) (g := shares (allocation q Y)) ht
  by
    rw [triples_add (fun _ _ _ => (C₀:ℝ) / 2^49) (rootMixed (adjustedRoot q Y)),
        triples_constant, allocation_total hm Y] at he
    unfold Scalar.Spectral Scalar.base
    linarith only [he, radial_bound hy, root_le hy hs q]

theorem exclude (hy : admissible Y) (hs : Stationary Y) (hm : Mesh Y q)
    (ht : Four q Y) {U : ℝ} (hu : U ≤ 18528753615/100000000)
    (hpos : 0 < Scalar.net q) : U < energy Y :=
  Scalar.exclude hy hm hu
     (Scalar.shift hy hm.toValidCounts (spectral hy hs hm.toValidCounts ht U)) hpos

end T22.Rank.TripleSum
