import T22.Rank
import T22.RankAug
import T22.RankStar

/-! Assemble the checked arithmetic with the pointwise triple estimates.
The two different degree corrections are applied to the same original
spectral estimate, in separate proof branches. -/
noncomputable section
namespace T22.Rank

def RoundedBase (a : ℕ) (b : ℤ) : Prop :=
  b * 2^60 * 100000000 ≤ (a:ℤ) *
    ((1540 * Scalar.C₀ * 2^49 - 22 * Scalar.zsum) * 100000000 - 18528753615*2^98)

theorem first_base : RoundedBase 250 (-3932068011008) := by unfold RoundedBase; decide +kernel
theorem second_base : RoundedBase 292 (-4592655436857) := by unfold RoundedBase; decide +kernel

theorem RoundedBase.bound {a : ℕ} {b : ℤ} (h : RoundedBase a b) {U : ℝ}
    (hu : U ≤ 18528753615/100000000) : supportUnit * b ≤ a * Scalar.base U :=
  have he := (Int.cast_le (R := ℝ)).mpr h
  have ha := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) a)
  by
    push_cast at he
    unfold Scalar.base supportUnit
    linarith only [he, ha]

def scaled (a q : ℕ) (Y : Config) (i j : Label) : ℝ := (a:ℝ) * Aug.price q Y i j

namespace Screen

variable {Y : Config} {U : ℝ} {q a : ℕ} {w : Witness}

theorem ofFour (hy : admissible Y) (hs : Stationary Y) (hm : Mesh Y q)
    (ht : TripleSum.Four q Y) (hu : U ≤ 18528753615/100000000)
    (hpos : 0 < Scalar.net q) : Screen Y U :=
  .scalar q hm hu (TripleSum.spectral hy hs hm.toValidCounts ht U) hpos

/-- The comparison may give a new minimum to the sum of all supports,
including a bonus from a consistent choice of inserted edges. -/
theorem aggregate (hy : admissible Y) (hs : Stationary Y) (hm : ValidCounts q)
    (ht : TripleSum.Four q Y) (ha : 0 < a) (m : Pairs)
    (hl : supports Y w.realZ (scaled a q Y) m)
    (hn : supportUnit * w.base + pairs w.support ≤ a * Scalar.base U + pairs m)
    (hc : w.check = true) : Screen Y U :=
  let p := fun i j => scaled a q Y i j + w.support i j - m i j
  have hp : supports Y w.realZ p w.support :=
    fun i j hij => by dsimp only [p]; linarith only [hl i j hij]
  have hbase := Aug.estimate hy (TripleSum.spectral hy hs hm ht U)
  have he := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) a)
  have hg : supportUnit * w.base + pairs p ≤ a * (energy Y - U) := by
    simp only [p, scaled, pairs_sub, pairs_add, pairs_scale]
    linarith only [he, hn]
  .matrix w a p (Nat.cast_pos.mpr ha) hg hp hc

theorem ofRank (hy : admissible Y) (hs : Stationary Y) (hm : ValidCounts q)
    (ht : TripleSum.Four q Y) (hu : U ≤ 18528753615/100000000)
    (ha : 0 < a) (hb : RoundedBase a w.base)
    (hl : supports Y w.realZ (scaled a q Y) w.support)
    (hc : w.check = true) : Screen Y U :=
  aggregate hy hs hm ht ha w.support hl (add_le_add (hb.bound hu) le_rfl) hc

theorem ofStars (hy : admissible Y) (hs : Stationary Y) (hm : ValidCounts q)
    (ht : TripleSum.Four q Y) (hu : U ≤ 18528753615/100000000)
    (ha : 0 < a) {b : ℤ} (hb : RoundedBase a b)
    {W : Star.Marking} (hw : Star.Valid q W) {strong weak : Pairs}
    (hsym : ∀ i j, strong i j = strong j i) (hweak : ∀ i j, weak i j = weak j i)
    {p : Star.Potential} {lower : ℝ} (hp : Star.Certificate q (Star.extra strong weak) p lower)
    (hl : supports Y w.realZ (scaled a q Y) (Star.active W strong weak))
    (hn : supportUnit * w.base + pairs w.support ≤ supportUnit * b + pairs strong + lower/2)
    (hc : w.check = true) : Screen Y U :=
  aggregate hy hs hm ht ha (Star.active W strong weak) hl
    (by linarith only [hb.bound hu, hn, Star.lower_bound hw hsym hweak hp]) hc

end Screen
end T22.Rank
