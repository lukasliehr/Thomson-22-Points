import T22.FaceSolidPair
import T22.RefStrongApply

/-! Convert a sum over pairs, with one positive credit per unordered
pair, and the directed triple ledger into the doubled energy bound. -/
noncomputable section
namespace T22.Labelled.Seal.Solid
open CAP.ThreePoint CAP.Wsos Finset Unordered

namespace Book

variable (a : Book) (g : Case)

def sumFees : ℕ :=
  sum22 fun i => sum22 fun j =>
    if i != j then CAP.slot 128 a.credits (22 * min i j + max i j) else 0

theorem sumFees_eq : (a.sumFees : ℝ) = 10^30 * off a.fee := by
  have eq (i j : Label) :
      22 * min i.val j.val + max i.val j.val = num i j := by
    unfold num
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h,min_eq_left (Fin.le_def.mp h),max_eq_right (Fin.le_def.mp h)]
    · rw [min_eq_right h,max_eq_left h,min_eq_right (Fin.le_def.mp h),max_eq_left (Fin.le_def.mp h)]
  simp only [sumFees,sum22_cast,Nat.cast_ite,Nat.cast_zero,bne_iff_ne,ne_eq,Fin.val_inj,
    eq,off,fee,raw,mul_sum,mul_ite,mul_zero,mul_div_cancel₀ _ (by norm_num : (10:ℝ)^30 ≠ 0)]

def balanced :=
  Nat.blt (22^3 * 2^127 + 6*g.led.fixed + 6*37057509230*10^22) (g.led.credit + 3*a.sumFees)

theorem surplus (ok : validStore g.rows = true) (hc : ∀ i, g.costs i = true)
    (h : a.balanced g = true) {Y : Config} (ha : admissible Y) :
    2*185.28753615 + 20/10^6 <
      dsum3 g.credit / 6 - (∑ i, g.forms.roots Y i i i) - trace (g.forms.zonal Y) + off a.fee/2 := by
  have e : (22:ℝ)^3 * 2^127 + 6*g.led.fixed + 6*37057509230*10^22 <
      (g.led.credit:ℝ) + 3*a.sumFees := by exact_mod_cast (Nat.blt_eq.mp h)
  rw [Ledger.fixed_cast,Ledger.credit_cast,sumFees_eq] at e
  have r : 10^30 * (∑ i, g.forms.roots Y i i i) ≤ ∑ i, g.led.rawRoot i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => (g.cost_bounds ok ha i (hc i)).1)
  have z : 10^30 * trace (g.forms.zonal Y) ≤ ∑ i, g.led.rawZ i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => (g.cost_bounds ok ha i (hc i)).2)
  have tr : dsum3 g.credit = dsum3 g.led.rawTriple / 10^30 :=
    by simp only [dsum3,sum3,Case.credit,sum_div,ite_div,zero_div]
  rw [tr]
  linarith only [r,z,e]

theorem upper {Y : Config} {c : Triple} (ha : admissible Y)
    (hc : ∀ i j k, Distinct3 i j k → c i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k)
    (hp : ∀ i j, i ≠ j → a.Value g Y i j) :
    dsum3 c / 6 - (∑ i, g.forms.roots Y i i i) - trace (g.forms.zonal Y) + off a.fee/2 ≤
      2 * energy Y := by
  have h₁ := share_bound (g.forms.roots_nonneg ha) hc
  have h₂ : 0 ≤ off (g.forms.zonal Y) + trace (g.forms.zonal Y) :=
    (g.forms.zonal_nonneg ha).trans_eq (off_total _).symm
  let b := allocated (g.forms.roots Y) (g.forms.shares Y)
  let z := g.forms.zonal Y
  have bound (i j : Label) (h : i ≠ j) :
      b i j + (z i j + z i j) + a.fee i j ≤ ‖Y i-Y j‖⁻¹ + ‖Y i-Y j‖⁻¹ :=
    by simpa only [Value,K,extras,Case.Zero,Polynomial.eval_zero,sub_zero,two_mul] using hp i j h
  have h₃ : off b + (off z + off z) + off a.fee ≤ 2 * energy Y + 2 * energy Y := by
    simpa only [off_add,off_energy] using off_le bound
  dsimp only [b,z] at h₃
  linarith only [h₁,h₂,h₃]

end Book
end T22.Labelled.Seal.Solid
