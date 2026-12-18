import T22.RankAngular

/-! Quadratic forms for the global inequality. -/
noncomputable section
namespace T22.Rank.TripleSum
open Finset Matrix Labels Scalar CAP.ThreePoint
open scoped RealInnerProductSpace

def component (q : ℕ) (Y : Config) (i j : Label) (r : ℕ) : ℝ :=
  if j ≠ i then phi (edge q i j).toNat ⟪Y i,Y j⟫ r else 0

def zeroOrder (q : ℕ) (Y : Config) (i j k : Label) : ℝ :=
  ∑ r ∈ range 16, component q Y i j r * component q Y i k r

theorem component_sum (q : ℕ) (Y : Config) (i : Label) (r : ℕ) :
    ∑ j, component q Y i j r = Scalar.Z q Y i r := by
  unfold component Scalar.Z
  rw [← sum_filter]
  exact sum_congr (by ext j; simp) (fun _ _ => rfl)

theorem zero_eq (q : ℕ) (Y : Config) : sum3 (zeroOrder q Y) = rooted q Y :=
  sum_congr rfl fun i _ =>
    calc
      _ = ∑ j, ∑ r ∈ range 16, ∑ k, component q Y i j r * component q Y i k r :=
        sum_congr rfl fun j _ => sum_comm
      _ = ∑ r ∈ range 16, ∑ j, ∑ k, component q Y i j r * component q Y i k r := sum_comm
      _ = _ := by simp only [← mul_sum, ← sum_mul, component_sum, sq]

def adjustedRoot (q : ℕ) (Y : Config) :=
  zeroOrder q Y + (higher q Y).S Y - mixedForce Y (multiplier q Y)

theorem zero_diag (q : ℕ) (Y : Config) : rootConst (adjustedRoot q Y) = 0 :=
  sum_eq_zero fun i _ => by
    simp [adjustedRoot, Roots.S, higher, zeroOrder, component, mixedForce]

variable {Y : Config} {q : ℕ}

theorem root_le (hy : admissible Y) (hs : Stationary Y) (q : ℕ) :
    rooted q Y ≤ pairs (rootPair (adjustedRoot q Y)) + triples (rootMixed (adjustedRoot q Y)) :=
  have h := (higher q Y).pos hy
  have tot : sum3 (adjustedRoot q Y) =
      sum3 (zeroOrder q Y) + sum3 ((higher q Y).S Y) - sum3 (mixedForce Y (multiplier q Y)) := by
    simp only [sum3, adjustedRoot, Pi.sub_apply, Pi.add_apply, sum_sub_distrib, sum_add_distrib]
  by
    rw [root_identity] at h
    rw [← root_identity, zero_diag, zero_add, zero_eq, force_zero hs] at tot
    linarith only [h, tot]

def radial (Y : Config) (i j : Label) : ℝ :=
  ∑ k ∈ range 18, (zonal k:ℝ)^2 / 2^98 * Zonal.P (k+1) ⟪Y i,Y j⟫

theorem radial_nonneg (hy : admissible Y) :
    0 ≤ ∑ i, ∑ j, radial Y i j :=
  have hp (k : ℕ) : 0 ≤ ∑ i, ∑ j, Zonal.P (k+1) ⟪Y i,Y j⟫ := by
    simpa [Matrix.vecMulVec] using!
      Zonal.projection (posSemidef_vecMulVec_self_star (fun _ : Label => (1:ℝ))) hy.2 (k+1)
  let f := fun i j k => (zonal k:ℝ)^2 / 2^98 * Zonal.P (k+1) ⟪Y i,Y j⟫
  calc
    _ ≤ ∑ k ∈ range 18, ∑ i, ∑ j, f i j k :=
      sum_nonneg fun k _ => by
        simpa only [f, mul_sum] using!
          mul_nonneg (show 0 ≤ (zonal k:ℝ)^2 / 2^98 by positivity) (hp k)
    _ = ∑ i, ∑ k ∈ range 18, ∑ j, f i j k := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem radial_bound (hy : admissible Y) :
    0 ≤ 22 * (zsum:ℝ)/2^98 + 2 * pairs (radial Y) :=
  have hs (i j) : radial Y i j = radial Y j i := by
    simp only [radial, real_inner_comm (Y i) (Y j)]
  have hd (i) : radial Y i i = (zsum:ℝ) / 2^98 := by
    simp [radial, hy.2, Zonal.P_one, zsum, isum_eq, sum_div]
  by simpa only [split_sum _ hs, hd, sum_const, card_univ, show Fintype.card Label = 22 by decide,
       nsmul_eq_mul, Nat.cast_ofNat, mul_div_assoc] using! radial_nonneg hy

end T22.Rank.TripleSum
