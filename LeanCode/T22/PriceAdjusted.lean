import T22.PriceLedger
import T22.DirectCover
import T22.RankFour

/-! Add the same stationary inequality with weight three on each of
the 10,334 calibrated comparisons. This step uses all four triple
proofs and the original degree correction at the actual product. -/
noncomputable section
namespace T22.Price
open Finset Rank
open scoped RealInnerProductSpace

def adjusted (q : ℕ) (s : Sheet) :=
  ∀ i j : Label, i < j → ∀ z : TypeKey, z.allowed q i j →
    ∀ (t r : ℝ), t ∈ Set.Icc z.lower z.upper → r > 0 → r^2 = 2-2*t →
    s.pairLo i j + correction s.prices i j z ≤
      r⁻¹ + 3 * Direct.amount (kind q i j) t - 2 * kernel s i j t / 2^30

structure Calibrated (q : ℕ) (s : Sheet) : Prop where
  stars : StarCheck q s
  rows : adjusted q s
  total : ceiling < s.total + 3 * Scalar.base ceiling

variable {Y : Config} {q : ℕ} {s : Sheet}

def plain (Y : Config) (i j : Label) := ‖Y i - Y j‖⁻¹

def comparison (q : ℕ) (s : Sheet) (Y : Config) (i j : Label) :=
  plain Y i j + 3 * Aug.price q Y i j - (2/2^30)*charge s.F Y i j

theorem calibrated_pair (h : adjusted q s) (hy : Census.State Y q) (hb : Compatible Y q)
    (i j : Label) (hij : i < j) :
    s.pairLo i j + rebate q (actual Y q) s.prices i j ≤ comparison q s Y i j :=
  have ha := hy.minimal.1
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne hij.ne))
  have ht : ‖Y i - Y j‖^2 = 2 - 2*⟪Y i,Y j⟫ :=
    (norm_sub_sq_real _ _).trans (by rw [ha.2,ha.2]; ring)
  have hu := h i j hij _ (key_allowed hy hij) _ _ (key_interval hy hb hij) hp ht
  by simpa only [correction_eq,kernel,charge,comparison,plain,Direct.amount_pair,
    div_mul_eq_mul_div] using hu

theorem calibrated_total (q : ℕ) (s : Sheet) (Y : Config) :
    pairs (comparison q s Y) =
      energy Y + 3 * pairs (Aug.price q Y) - (2/2^30) * pairs (charge s.F Y) :=
  (pairs_sub (fun i j => plain Y i j + 3 * Aug.price q Y i j)
    (fun i j => (2/2^30) * charge s.F Y i j)).trans
      (congrArg₂ (· - ·) ((pairs_add _ _).trans
        (congrArg (energy Y + ·) (pairs_scale _ _))) (pairs_scale _ _))

theorem calibrated_bound (h : Calibrated q s) (hy : Census.State Y q)
    (hb : Compatible Y q) (hn : ¬ Census.Full Y q) :
    s.total + 3 * Scalar.base ceiling ≤ energy Y + 3 * (energy Y - ceiling) :=
  have hw := admissible_stars hy hb hn
  have hs := h.stars
  have lower : (∑ i, s.starLo i) + bonus s.prices ≤ pairs (rebate q (actual Y q) s.prices) :=
    (add_le_add_left (sum_le_sum (s := univ) (fun i _ => hs.lower i (actual Y q i) (hw.localChoice i)))
      _).trans (slack hs.positive hw)
  have hp := (pairs_add _ _).symm.trans_le
    ((pairs_mono (calibrated_pair h.rows hy hb)).trans_eq (calibrated_total q s Y))
  have ht := Aug.estimate hy.minimal.1 (Census.rank_spectral hy ceiling)
  have hz := zonal_trace s.F hy.minimal.1 (by decide)
  by unfold Sheet.total; linarith only [lower,hp,ht,hz]

theorem calibrated_excludes (h : Calibrated q s) (hy : Census.State Y q)
    (hb : Compatible Y q) (hn : ¬ Census.Full Y q) : ceiling < energy Y :=
  have he := h.total.trans_le (calibrated_bound h hy hb hn)
  by linarith only [he]

end T22.Price
