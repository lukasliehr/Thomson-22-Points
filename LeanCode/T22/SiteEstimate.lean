import T22.SiteGroup
import T22.SiteSum
import T22.DirectGather

/-! Graph exclusion by a 44-bit field of independent choices of rows.
The classifier does not change the underlying degrees or mesh. -/
noncomputable section
namespace T22.Site
open CAP Rank Rank.Labels Rank.Scalar Rank.Direct.Fast Rank.Direct.Wide Finset
open scoped RealInnerProductSpace

abbrev Bounds := ∀ {v : Kind}, v.valid → ∀ {a b : ℕ}, a < 4 → b < 4 → Valid v a b

def pick (x i : ℕ) := slot 2 x i
def label (q x : ℕ) (i : Label) := 4 * (degree q i - 4) + pick x i
def rawScore (q x : ℕ) (i j : Label) :=
  if degree q i ≤ degree q j then score (kind q i j) (pick x i) (pick x j)
  else score (kind q i j) (pick x j) (pick x i)

theorem pick_lt (x i : ℕ) : pick x i < 4 := slot_lt _ _ _

theorem label_lt {q : ℕ} (h : ValidCounts q) (x : ℕ) (i : Label) : label q x i < 28 :=
  have hv := h.deg i
  have hw := pick_lt x i
  by unfold label; omega

def target (q x : ℕ) (Y : Config) (i j : Label) :=
  250 * (origin q Y i j - fee (label q x) q Y i j)

variable {q : ℕ} {Y : Config}

theorem price_sym (v : Kind) (i j : ℕ) (t : ℝ) :
    price siteData v i j t = price siteData v j i t := by
  simp only [price_eq, adjusted, add_comm (siteData.corrValue v.e i _) (siteData.corrValue v.e j _),
    add_comm (siteData.diagValue i) (siteData.diagValue j), zone_swap i j]

theorem price_target (q x : ℕ) (Y : Config) (i j : Label) :
    price siteData (kind q i j) (label q x i) (label q x j) ⟪Y i,Y j⟫ = target q x Y i j := by
  simp only [price_eq, adjusted, target, origin, kind, fee, corr, diag, zone,
    edge_swap q j i, real_inner_comm (Y i) (Y j)]
  ring

theorem entry_le (h : Bounds) (ha : admissible Y) (hm : Mesh Y q)
    (x : ℕ) (i j : Label) (ij : i < j) :
    (rawScore q x i j : ℝ) ≤ 1000000 * target q x Y i j :=
  have hv := kind_valid hm.toValidCounts ij
  have hd := kind_contains ha hm ij
  have apply (a b : ℕ) := h hv (pick_lt x a) (pick_lt x b) _ hd
  if e : degree q i ≤ degree q j then
    by simpa only [rawScore, if_pos e, ← price_target, label, kind, min_eq_left e,
      max_eq_right e] using! apply i j
  else
    have ee := le_of_not_ge e
    have w := apply j i
    by
      rw [← price_target,price_sym]
      simpa only [rawScore, if_neg e, label, kind, min_eq_right ee,max_eq_left ee] using! w

end T22.Site
