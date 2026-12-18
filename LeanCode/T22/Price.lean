import T22.PriceDomain
import T22.Streams

/-! C15. A price witness is an independent lower bound for every star and
a family of univariate lower bounds for every feasible pair type. This
reduction does not enumerate the global sets of deleted edges. -/
noncomputable section
namespace T22.Price
open Finset Rank Rank.Labels
open scoped RealInnerProductSpace

def correction (p : Prices) (i j : Label) (z : TypeKey) :=
  (if z.weak then p.arc i j + p.arc j i else 0) + z.gone * p.loss i j

theorem correction_eq (Y : Config) (q : ℕ) (p : Prices) (i j : Label) :
    correction p i j (keyOf Y q i j) = rebate q (actual Y q) p i j := by
  by_cases e : j ∈ actual Y q i <;> simp [correction, keyOf, rebate, directed,
    show i ∈ actual Y q j ↔ j ∈ actual Y q i from reverse, e]

def kernel (s : Sheet) (i j : Label) (t : ℝ) : ℝ :=
  ∑ k, (gram s.F k i j : ℝ) * leg (k.val + 1) t

def Intervals (q : ℕ) (s : Sheet) :=
  ∀ i j : Label, i < j → ∀ z : TypeKey, z.allowed q i j →
    ∀ (t r : ℝ), t ∈ Set.Icc z.lower z.upper → r > 0 → r^2 = 2-2*t →
    s.pairLo i j + correction s.prices i j z ≤ r⁻¹ - 2 * kernel s i j t / 2^30

structure Approved (q : ℕ) (s : Sheet) : Prop where
  stars : StarCheck q s
  rows : Intervals q s
  total : ceiling < s.total

def Certificates := ∀ q, Census.split.has q → ¬ Census.weak.has q → ∃ s, Approved q s

variable {Y : Config} {q : ℕ}

theorem checked {s : Sheet} (h : Intervals q s) (hy : Census.State Y q)
    (hb : Compatible Y q) : PairCheck q (actual Y q) Y s :=
  fun i j hij =>
    have ha := hy.minimal.1
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hij.ne))
    have ht : ‖Y i - Y j‖^2 = 2 - 2*⟪Y i,Y j⟫ :=
      (norm_sub_sq_real _ _).trans (by rw [ha.2,ha.2]; ring)
    have hu := h i j hij _ (key_allowed hy hij) _ _ (key_interval hy hb hij) hp ht
    by simpa only [correction_eq,kernel,charge] using hu

theorem transition (h : Certificates) (hy : Census.State Y q)
    (hb : Compatible Y q) (hn : ¬ Census.Full Y q) (hm : Census.split.has q) :
    Census.weak.has q :=
  Classical.byContradiction fun hk =>
    let ⟨_,hs⟩ := h q hm hk
    have ht := screen (admissible_stars hy hb hn) hs.stars hs.total (checked hs.rows hy hb)
    (ht.exclude hy.minimal.1).not_ge hy.bound

end T22.Price
