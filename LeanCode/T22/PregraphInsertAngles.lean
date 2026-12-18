import T22.PregraphInsertFitBase
import T22.PregraphRegion
import T22.PregraphInsertTable
import T22.LocalEarlyWeighted

/-! Angular charges on a contact triangle or an inserted triangle.
The inserted side is the first argument. Its normalized box for
polynomial evaluation starts at 0.334. The angular estimate itself
uses the sharper geometric bound 0.334978. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open T22.ForceCross (R)
open T22.EarlyAngle
open T22.ForceBern (arg)

def strongAdj (x y z : ℝ) := scale rowInsert.sector * (ordinary x y z - 6/10^6)

def rimAdj (x y z : ℝ) := scale rowInsert.sector * (inserted x y z - 3/4000000) -
  scale rowInsert.weak * (corrected x y z + 7502/10^10) - scale levyInsert

theorem sector_nonneg : 0 ≤ scale rowInsert.sector :=
  div_nonneg (by exact_mod_cast (show 0 ≤ rowInsert.sector by decide +kernel)) (by norm_num)
theorem weak_nonneg : 0 ≤ scale rowInsert.weak :=
  div_nonneg (by exact_mod_cast (Nat.zero_le rowInsert.weak)) (by norm_num)

theorem strong_le (x y z : ℝ) (hx : x ∈ Price.Chart.box false false)
    (hy : y ∈ Price.Chart.box false false) (hz : z ∈ Price.Chart.box false false) :
    strongAdj x y z ≤ rowInsert.phase ⟨true,x⟩ ⟨true,y⟩ ⟨true,z⟩ +
      rowInsert.phase ⟨true,y⟩ ⟨true,x⟩ ⟨true,z⟩ +
      rowInsert.phase ⟨true,z⟩ ⟨true,x⟩ ⟨true,y⟩ := by
  have h : ordinary x y z - 6/10^6 ≤ total x y z := by
    linarith only [(abs_le.mp (ordinary_err hx hy hz)).1]
  refine (mul_le_mul_of_nonneg_left h sector_nonneg).trans_eq ?_
  simp only [Data.phase,bit,Bool.toNat_true,Nat.cast_one,one_mul,total,
    if_neg (not_lt.mpr hx.1),if_neg (not_lt.mpr hy.1),if_neg (not_lt.mpr hz.1),
    mul_zero,zero_mul,sub_zero,mul_add]

theorem rim_le (x y z : ℝ) (hx : x ∈ Price.Chart.box true false)
    (hy : y ∈ Price.Chart.box false true) (hz : z ∈ Price.Chart.box false true)
    (weak : x < 0.475) :
    rimAdj x y z ≤ rowInsert.phase ⟨true,x⟩ ⟨true,y⟩ ⟨true,z⟩ +
      rowInsert.phase ⟨true,y⟩ ⟨true,x⟩ ⟨true,z⟩ +
      rowInsert.phase ⟨true,z⟩ ⟨true,x⟩ ⟨true,y⟩ - scale levyInsert := by
  unfold rimAdj
  apply sub_le_sub _ le_rfl
  have h : inserted x y z - 3/4000000 ≤ total x y z := by
    linarith only [(abs_le.mp (inserted_err hx hy hz)).1]
  have ht : (0.475-x)/0.14*Price.Chart.turn x y z ≤ corrected x y z + 7502/10^10 := by
    linarith only [(abs_le.mp (weighted_err hx hy hz)).2]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h sector_nonneg)
    (mul_le_mul_of_nonneg_left ht weak_nonneg)).trans_eq ?_
  have h₀ : (0.475:ℝ) ≤ 0.515 := by norm_num
  simp only [Data.phase,bit,Bool.toNat_true,Nat.cast_one,one_mul,total,
    if_pos weak,if_neg (not_lt.mpr (h₀.trans hy.1)),if_neg (not_lt.mpr (h₀.trans hz.1)),
    mul_zero,zero_mul,sub_zero,mul_add]
  ring

def centered (i : Fin 3) := R.nat 2 * R.onevar i - R.nat 1
def insertedX := R.divide (R.nat 141000 * R.onevar 0 - R.nat 70989) 70011

def strongAdjR : R := lit rowInsert.sector *
  (strongR (centered 0) (centered 1) (centered 2) - R.divide (R.nat 6) (10^6))

def rimAdjR : R := lit rowInsert.sector *
  (weakR insertedX (centered 1) (centered 2) - R.divide (R.nat 3) 4000000) -
  lit rowInsert.weak * (weightedR insertedX (centered 1) (centered 2) +
    R.divide (R.nat 7502) (10^10)) - lit levyInsert

theorem strong_arg (x : ℝ) : Strong.Model.unit (arg (span 6) x) = 2*x - 1 := by
  rw [show span 6 = ⟨475,795⟩ from rfl]
  norm_num [Strong.Model.unit,arg,ForceBern.width]
  ring

theorem rim_arg (x : ℝ) : Moment.Theta.rim (arg (span 7) x) = 2*x - 1 := by
  rw [show span 7 = ⟨515,795⟩ from rfl]
  norm_num [Moment.Theta.rim,arg,ForceBern.width]
  ring

theorem inserted_arg (x y z : ℝ) :
    Moment.Theta.weak (arg (span 8) x) = insertedX.val x y z := by
  rw [show span 8 = ⟨334,475⟩ from rfl]
  norm_num [Moment.Theta.weak,arg,ForceBern.width,insertedX,R.val_div _ _ (by decide : 0 < 70011)]
  ring

theorem strongAdjR_eq (x y z : ℝ) :
    strongAdjR.val x y z = strongAdj (arg (span 6) x) (arg (span 6) y) (arg (span 6) z) := by
  simp only [strongAdjR,strongAdj,ordinary,R.val_mul,R.val_sub,lit_val,strongR_val,centered,
    R.val_div _ _ (show 0 < (10^6:ℕ) by decide),R.val_nat,R.val_var,strong_arg,
    Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rfl

theorem rimAdjR_eq (x y z : ℝ) :
    rimAdjR.val x y z = rimAdj (arg (span 8) x) (arg (span 7) y) (arg (span 7) z) := by
  simp only [rimAdjR,rimAdj,inserted,corrected,R.val_mul,R.val_sub,R.val_add,lit_val,
    weakR_val,weightedR_val,centered,R.val_div _ _ (show 0 < (10^10:ℕ) by decide),
    R.val_div _ _ (show 0 < 4000000 by decide),R.val_nat,R.val_var,
    inserted_arg x y z,rim_arg,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rfl

end T22.Pregraph.Insert.Fit
