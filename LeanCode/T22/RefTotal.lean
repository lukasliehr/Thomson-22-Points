import T22.LocalLabelledWitness
import T22.RefArith

/-! Relate the integer ledger and the bound of the labelled sheet. The
signed triple constants round down, the losses and both costs round up.
An input triple is counted in each of its six orders. -/
noncomputable section
namespace T22.Labelled
open Finset CAP.ThreePoint CAP.Wsos

theorem sum22_cast (f : Nat → Nat) :
    (sum22 f : ℝ) = ∑ i : Label, (f i.val : ℝ) :=
  have h : ∀ n, Nat.rec (motive := fun _ => Nat) 0 (fun k r => Nat.add r (f k)) n =
      ∑ k ∈ range n, f k :=
    Nat.rec (motive := fun n => Nat.rec (motive := fun _ => Nat) 0 (fun k r => Nat.add r (f k)) n =
      ∑ k ∈ range n, f k)
      (sum_range_zero _).symm (fun k ih => (congrArg (· + f k) ih).trans (sum_range_succ _ _).symm)
  have he : sum22 f = ∑ i : Label, f i.val :=
    (h 22).trans (Fin.sum_univ_eq_sum_range f 22).symm
  by rw [he,Nat.cast_sum]

namespace Ledger

def rawTriple (t : Ledger) (i j k : Label) : ℝ :=
  (t.net i.val j.val k.val : ℝ) - 2^127

def rawLoss (t : Ledger) (i j : Label) : ℝ := t.loss i.val j.val
def rawRoot (t : Ledger) (i : Label) : ℝ := Labelled.slot t.roots i.val
def rawZ (t : Ledger) (i : Label) : ℝ := Labelled.slot t.traces i.val

theorem triple_raw (t : Ledger) (i j k : Label) :
    ((if i.val != j.val && i.val != k.val && j.val != k.val then t.net i.val j.val k.val
      else 2^127 : ℕ) : ℝ) =
      (if Distinct3 i j k then t.rawTriple i j k else 0) + 2^127 :=
  have h : (i.val != j.val && i.val != k.val && j.val != k.val) = true ↔ Distinct3 i j k := by
    simp [Distinct3, Fin.val_inj, and_assoc]
  if hi : Distinct3 i j k then
    by simp only [if_pos (h.mpr hi),if_pos hi,rawTriple,sub_add_cancel]
  else by simp only [if_neg (mt h.mp hi),if_neg hi,Nat.cast_pow,Nat.cast_ofNat,zero_add]

theorem credit_cast (t : Ledger) :
    (t.credit : ℝ) = dsum3 t.rawTriple + 22^3 * 2^127 := by
  simp only [credit,sum22_cast,triple_raw,dsum3,sum3,sum_add_distrib,sum_const,
     card_univ,Label,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

theorem debit_cast (t : Ledger) : (t.debit : ℝ) = off t.rawLoss := by
  simp only [debit,sum22_cast,off,rawLoss, Nat.cast_ite, Nat.cast_zero,
    bne_iff_ne, ne_eq,Fin.val_inj]

theorem fixed_cast (t : Ledger) :
    (t.fixed : ℝ) = (∑ i, t.rawRoot i) + (∑ i, t.rawZ i) := by
  simp only [fixed,sum22_cast, rawRoot, rawZ,Nat.cast_add,sum_add_distrib]

theorem total_raw {t : Ledger} {b : Nat} (h : t.totalCheck b = true) :
    22^3 * (2:ℝ)^127 + 3*off t.rawLoss +
      6*((∑ i, t.rawRoot i) + (∑ i, t.rawZ i)) + 6*b*10^12 ≤
      dsum3 t.rawTriple + 22^3 * 2^127 :=
  have h₀ : 22^3 * (2:ℝ)^127 + 3*t.debit + 6*t.fixed + 6*b*10^12 ≤ (t.credit : ℝ) :=
    by exact_mod_cast (Nat.ble_eq.mp h)
  by simpa only [credit_cast, debit_cast, fixed_cast] using h₀

/-- Local comparisons against the stored directed-rounding ledger. -/
structure Rounding (t : Ledger) (S : Sheet) : Prop where
  triple : ∀ i j k, Distinct3 i j k → t.rawTriple i j k ≤ 10^30 * S.c i j k
  loss : ∀ i j, i ≠ j → 10^30 * S.ε i j ≤ t.rawLoss i j
  root : ∀ i, 10^30 * S.data.rootCost i ≤ t.rawRoot i
  trace : ∀ i, 10^30 * S.data.labelCost i ≤ t.rawZ i

theorem total_sound {t : Ledger} {S : Sheet} {b : Nat} (h : t.totalCheck b = true)
    (hr : t.Rounding S) : (b:ℝ) / 10^18 ≤ S.bound :=
  have ht : dsum3 t.rawTriple ≤ 10^30 * dsum3 S.c :=
    (dsum3_le hr.triple).trans_eq (dsum3_smul _ _)
  have he : 10^30 * off S.ε ≤ off t.rawLoss :=
    have e : off (fun i j => 10^30 * S.ε i j) = 10^30 * off S.ε := by
      simp only [off,mul_sum,mul_ite,mul_zero]
    e.symm.trans_le (off_le hr.loss)
  have hroot : 10^30 * (∑ i, S.data.rootCost i) ≤ ∑ i, t.rawRoot i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => hr.root i)
  have hz : 10^30 * (∑ i, S.data.labelCost i) ≤ ∑ i, t.rawZ i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => hr.trace i)
  by unfold Sheet.bound; linarith only [total_raw h, ht, he, hroot, hz]

end Ledger
end T22.Labelled
