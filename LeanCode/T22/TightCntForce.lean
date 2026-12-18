import T22.TightCntModel
import T22.TightCntTotals
import T22.ForceValAnalytic

/-! All six directed corners, radial lower bounds, and the aggregate
inequality with the affine count and local losses still visible. -/
noncomputable section
namespace T22.TightCnt.Data
open T22.DrawingCounts
open Rank hiding gram degree neighbors
open T22.Rank.TripleSum T22.ForceLocal

open Finset
theorem bound_var (D : Data) {x : Side} (h : x.allowed) : |D.weight x| ≤ D.bound x.e :=
  have hw : 0 < ForceBern.width (box x.e) := by cases x.e <;> decide
  have hh := (ForceBern.Span.param hw h).1
  have he : |x.normArg| ≤ 1 :=
    abs_le.mpr ⟨by unfold Side.normArg; linarith [hh.1], by unfold Side.normArg; linarith [hh.2]⟩
  (abs_sum_le_sum_abs (fun j => scale ((D.st x.e).getD j 0) * CAP.Wsos.tV x.normArg j) (range (D.st x.e).length)).trans (sum_le_sum fun j _ => (abs_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) (CAP.Wsos.abs_tV_le he j)))

def price (D : Data) (Y : Config) (i j : I) := D.pair (tag Y i j)
def zone (D : Data) (Y : Config) (i j : I) := 2 * D.total (gram Y i j)

theorem zone_positive {Y : Config} (D : Data) (ha : admissible Y) :
    0 ≤ 22*D.mass + pairs (D.zone Y) :=
  have hp (n : Fin 26) : 0 ≤ ∑ i, ∑ j, D.z n ^ 2 * Rank.Zonal.P (n.val+1) (gram Y i j) := by
    simpa [mul_sum,gram,Matrix.vecMulVec] using!
      mul_nonneg (sq_nonneg (D.z n)) (Rank.Zonal.projection
        (Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1:ℝ))) ha.2 (n.val+1))
  have h : 0 ≤ ∑ i, ∑ j, D.total (gram Y i j) :=
    (sum_nonneg fun n _ => hp n).trans_eq (Rank.rotate_sum _).symm
  have e (i j : I) : D.total (gram Y i j) = D.total (gram Y j i) :=
    congrArg _ (real_inner_comm _ _)
  have he (i : I) : D.total (gram Y i i) = D.mass := by
    simp [total,mass,gram,ha.2,Rank.Zonal.P_one]
  by
    rw [Rank.split_sum _ e] at h
    unfold zone
    simpa only [Rank.pairs_scale,he,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] using! h

variable {D : Data} {Y : Config} {i j k : I}

private theorem force_error {u x y x' y' b e : ℝ}
    (hu : |u| ≤ 1) (hx : |x| ≤ b) (hy : |y-y'| ≤ e) (he : x' = x * (y' * u)) :
    u*x*y - b*e ≤ x' :=
  have h₁ : |u*x| ≤ b := (abs_mul u x).trans_le
    ((mul_le_mul_of_nonneg_right hu (abs_nonneg x)).trans ((one_mul |x|).trans_le hx))
  have h₂ : |u*x*(y-y')| ≤ b*e := (abs_mul _ _).trans_le
    (mul_le_mul h₁ hy (abs_nonneg _) ((abs_nonneg _).trans hx))
  by linarith only [he,(abs_le.mp h₂).2]

theorem Inputs.corner (h : D.Inputs Y) (a : i ≠ j) (b : i ≠ k) :
    D.corr Y i j k ≤ D.term (tag Y i j) (tag Y i k) (tag Y j k) :=
  have he : |(D.inv (tag Y i k).e).approx (tag Y i k) - ‖Y i-Y k‖⁻¹^3| ≤
      (D.inv (tag Y i k).e).loss := by
    simpa only [root_distance h.adm] using h.prep.deriv (tag_allowed h.adm h.cap b)
  have hf : D.correction (tag Y i j) (tag Y i k) (tag Y j k) ≤ mixedForce Y (D.weights Y) i j k :=
    force_error (ForceVal.mixed_abs h.adm i j k) (D.bound_var (tag_allowed h.adm h.cap a))
      he (mixed_eq Y (D.weights Y) a)
  sub_le_sub (D.root Y i j k a b).le hf

theorem Inputs.mixed_bound (h : D.Inputs Y) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    rootMixed (D.corr Y) i j k ≤ D.mixed (tag Y i j) (tag Y i k) (tag Y j k) :=
  have h₁ := h.corner a b
  have h₂ := h.corner b a
  have h₃ := h.corner a.symm c
  have h₄ := h.corner c a.symm
  have h₅ := h.corner b.symm c.symm
  have h₆ := h.corner c.symm b.symm
  by
    simp only [tag_swap Y j i,tag_swap Y k i,tag_swap Y k j] at h₂ h₃ h₄ h₅ h₆
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆

def bonus (D : Data) (Y : Config) (i j k : I) :=
  D.credit (tag Y i j) (tag Y i k) (tag Y j k)

theorem Inputs.comparison (h : D.Inputs Y) (hc : D.Checked) (i j k : I)
    (a : i < j) (b : j < k) :
    D.c/2^49 + rootMixed (D.corr Y) i j k ≤
      shares (fun u v _ => D.price Y u v / 20) i j k + D.bonus Y i j k :=
  have c := (a.trans b).ne
  have ht := hc _ _ _ (tag_allowed h.adm h.cap a.ne) (tag_allowed h.adm h.cap c)
    (tag_allowed h.adm h.cap b.ne) (ForceBern.gram_det h.adm i j k)
  have hm := h.mixed_bound a.ne c b.ne
  by
    simp only [shares,price,bonus]
    linarith only [hm, show 0 ≤ -D.c/2^49 +
      (D.pair (tag Y i j)+D.pair (tag Y i k)+D.pair (tag Y j k))/20 +
      D.credit (tag Y i j) (tag Y i k) (tag Y j k) - D.mixed (tag Y i j) (tag Y i k) (tag Y j k)
      from ht]


theorem Inputs.on_pair (h : D.Inputs Y) (i j : I) (hij : i < j) :
    shareSum (fun u v _ => D.price Y u v / 20) i j + rootPair (D.corr Y) i j +
      D.zone Y i j ≤ ‖Y i-Y j‖⁻¹ + 0 + 0 :=
  have hp : shareSum (fun u v _ => D.price Y u v / 20) i j = D.price Y i j := by
    rw [third_sum,sum_const,third_count hij.ne,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have he := h.prep.approx (tag_allowed h.adm h.cap hij.ne)
  have hdiag (u v : I) : (D.columns Y).S Y u u v = 0 := by simp [columns,FullRoots.S]
  have hdiag' (u v : I) : (D.columns Y).S Y u v u = 0 := by simp [columns,FullRoots.S]
  have htag (k : I) : tag Y k k = ⟨false,1⟩ := by simp [tag,flag_diag,gram,h.adm.2]
  have c : rootPair (D.corr Y) i j =
      rootPair ((D.columns Y).S Y) i j - rootPair (mixedForce Y (D.weights Y)) i j := by
    simp only [rootPair,corr,Pi.sub_apply]; ring
  by
    rw [root_distance h.adm] at he
    rw [hp,c,force_diagonal h.adm (D.weights_swap Y) hij.ne]
    simp only [price,pair,zone,rootPair,hdiag,hdiag',D.root Y i j j hij.ne hij.ne,
      D.root Y j i i hij.ne' hij.ne',htag,tag_swap Y j i,weights,add_zero]
    simp only [tag] at he ⊢
    linarith only [he]

theorem Inputs.aggregate (h : D.Inputs Y) (hs : Stationary Y) (hc : D.Checked) :
    1540 * (D.c / 2^49) - 22 * ((D.row.squareSum:ℝ) / 2^98) ≤
      energy Y + triples (D.bonus Y) :=
  have ht := account (Y := Y) (fun u v _ => D.price Y u v / 20)
    (rootMixed (D.corr Y)) (fun _ _ _ => D.c / 2^49) (D.bonus Y)
    (rootPair (D.corr Y)) (D.zone Y)
    (fun _ _ => 0) (fun _ _ => 0) (rootConst (D.corr Y)) (22 * D.mass)
    (ForceVal.corrected_pos h.adm hs (D.columns Y) (D.weights Y)) (D.zone_positive h.adm)
    h.on_pair (h.comparison hc)
  by simpa only [triples_constant,D.zero,show pairs (fun _ _ => (0:ℝ)) = 0 by simp [pairs],
      sub_zero, add_zero, h.prep.mass] using! ht

end T22.TightCnt.Data
