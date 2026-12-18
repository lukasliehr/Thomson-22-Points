import T22.RankTiltAlgebra

/-! The choice of a shift is unrestricted within the checked bank. One
row is selected at each vertex and shared by all its incident pairs. -/
noncomputable section
namespace T22.Rank.Tilt
open T22.Site Rank Rank.Scalar Rank.Labels Finset
open scoped RealInnerProductSpace

abbrev Choice := Label → ℕ

def corr (a : Choice) (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  let e := (edge q i j).toNat
  siteData.corrValue e (a i) (Kind.arg e ⟪Y i,Y j⟫)
def diag (a : Choice) (i : Label) := siteData.diagValue (a i)
def zone (a : Choice) (Y : Config) (i j : Label) :=
  siteData.zoneValue (a i) (a j) ⟪Y i,Y j⟫
def fee (a : Choice) (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  2*(corr a q Y i j + corr a q Y j i) + (diag a i + diag a j)/21 + 2*zone a Y i j

def hNorm (a : Choice) := ∑ i, ∑ r ∈ range 16, h (a i) r ^ 2
def yNorm (a : Choice) := ∑ i, ∑ k ∈ range 5, siteData.yValue (a i) k ^ 2

theorem zone_swap (i j : ℕ) (t : ℝ) :
    siteData.zoneValue i j t = siteData.zoneValue j i t :=
  sum_congr rfl fun k _ => by rw [mul_comm (siteData.yValue i k) (siteData.yValue j k)]

variable {Y : Config} {q : ℕ} {a : Choice}

theorem diag_sum (hm : ∀ i, a i < 28) :
    ∑ i, diag a i = hNorm a + yNorm a := by
  simp only [diag, diag_eq (hm _), sum_add_distrib, hNorm, yNorm]

theorem zone_sum (hy : admissible Y) (a : Choice) :
    0 ≤ yNorm a + 2 * pairs (zone a Y) :=
  have hs (i j : Label) : zone a Y i j = zone a Y j i := by
    rw [zone, zone, real_inner_comm, zone_swap]
  have hd (i : Label) : zone a Y i i = ∑ k ∈ range 5, siteData.yValue (a i) k ^ 2 := by
    simp [zone, Input.zoneValue, hy.2, leg_one, sq]
  have hz : 0 ≤ ∑ i, ∑ j, zone a Y i j :=
    let f := fun i j k => siteData.yValue (a i) k * siteData.yValue (a j) k *
          leg (k+1) ⟪Y i,Y j⟫
    calc
      _ ≤ ∑ k ∈ range 5, ∑ i, ∑ j, f i j k :=
        sum_nonneg fun k hk => zonal_nonneg hy (k := k+1) (by have := mem_range.mp hk; omega) _
      _ = ∑ i, ∑ k ∈ range 5, ∑ j, f i j k := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  by simpa only [split_sum _ hs, hd, yNorm] using! hz

theorem corr_sum (hm : ∀ i, a i < 28) (Y : Config) :
    pairs (fun i j => corr a q Y i j + corr a q Y j i) =
      ∑ i, ∑ r ∈ range 16, h (a i) r * Z q Y i r := by
  rw [directed_sum (corr a q Y)]
  simp only [corr, corr_eq _ _ (hm _), Z, mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem square_sum (hm : ∀ i, a i < 28) (Y : Config) :
    0 ≤ rooted q Y + hNorm a + 2 * pairs (fun i j => corr a q Y i j + corr a q Y j i) := by
  rw [corr_sum hm]
  simp only [rooted, hNorm, mul_sum, ← sum_add_distrib]
  exact sum_nonneg fun i _ => sum_nonneg fun r _ =>
    by linarith only [sq_nonneg (Z q Y i r + h (a i) r)]

theorem fee_bound (hy : admissible Y) (hm : ∀ i, a i < 28) :
    0 ≤ rooted q Y + pairs (fee a q Y) := by
  unfold fee
  simp only [pairs_add, pairs_scale, equal_charge, diag_sum hm]
  have hp := square_sum (q := q) hm Y
  rw [pairs_add] at hp
  linarith only [hp, zone_sum hy a]


end T22.Rank.Tilt
