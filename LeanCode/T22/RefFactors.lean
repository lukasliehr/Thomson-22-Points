import T22.RefCosts

/-! Construct the labelled Gram forms directly from their factor rows.
The feature polynomials for a non-root endpoint may vary arbitrarily.
Only the constant slot at that root contributes to the diagonal cost. -/
noncomputable section
namespace T22.Labelled.Factory
open Finset Matrix

def z (l : Fin 11) : Matrix Label Label ℤ := fun i j =>
  let a := (zMag l.val i.val j.val : ℤ)
  if zVal l.val i.val j.val < 2^31 then a else -a

theorem z_sq (l : Fin 11) (i j : Label) :
    (z l i j : ℝ) * (z l i j : ℝ) = (zMag l.val i.val j.val : ℝ)^2 :=
  by simp [z, apply_ite Int.cast, ← sq]

theorem norm_cast (i : Label) :
    (matrixNorm i.val : ℝ) = ∑ l : Fin 11, ∑ j : Label, (z l i j : ℝ) * (z l i j : ℝ) :=
  have h : ∀ n, Nat.rec (motive := fun _ => Nat) 0 (fun l s => s + rowNorm l i.val) n =
      ∑ l ∈ range n, rowNorm l i.val :=
    Nat.rec (motive := fun n => Nat.rec (motive := fun _ => Nat) 0 (fun l s => s + rowNorm l i.val) n =
      ∑ l ∈ range n, rowNorm l i.val) (sum_range_zero _).symm
      (fun l ih => (congrArg (· + rowNorm l i.val) ih).trans (sum_range_succ _ _).symm)
  have he : matrixNorm i.val = ∑ l : Fin 11, rowNorm l.val i.val :=
    (h 11).trans (Fin.sum_univ_eq_sum_range (fun l => rowNorm l i.val) 11).symm
  by simp only [he,Nat.cast_sum,rowNorm,sum22_cast,Nat.cast_pow,z_sq]

abbrev Feature := Label → Fin 6 → Label → Fin 106 → Uni
abbrev Share := Label → Label → Label → Uni

def factor (f : Feature) (i : Label) (k : Fin 6) : Angular where
  n := 106
  F := 1
  positive := Matrix.PosSemidef.one
  feature j a :=
    if i = j then
      if k = 0 ∧ a = 0 then Polynomial.C (-(rho i : ℝ) / 2^34) else 0
    else f i k j a

def data (f : Feature) (p : Share) : Data where
  nk := 6
  block := factor f
  nz := 11
  Z l := gram (z l) 34
  psd l := gram_psd (z l) 34
  share := p

theorem label_cost (f : Feature) (p : Share) (i : Label) :
    10^30 * (data f p).labelCost i ≤ refLedger.rawZ i :=
  have h : (10:ℝ)^30 * matrixNorm i.val ≤ (slot refLedger.traces i.val : ℝ) * 4^34 :=
    by exact_mod_cast traceCheck i
  have e : (data f p).labelCost i = (matrixNorm i.val : ℝ) / 4^34 :=
    by simp only [Data.labelCost, data, gram_entry, norm_cast, sum_div]
       rfl
  by simpa only [e,← mul_div_assoc,Ledger.rawZ] using
       (div_le_iff₀ (by norm_num : (0:ℝ)<4^34)).mpr h

theorem root_value (f : Feature) (p : Share) (i : Label) :
    (data f p).rootCost i = (rho i : ℝ)^2 / 4^34 := by
  unfold Data.rootCost Data.rootPoly data factor
  simp [Matrix.one_apply,plug,apply_ite (Polynomial.eval (1 : ℝ)),ite_mul,mul_ite,ite_and]
  norm_num [circle]
  ring

theorem root_cost (f : Feature) (p : Share) (i : Label) :
    10^30 * (data f p).rootCost i ≤ refLedger.rawRoot i :=
  have h : (10:ℝ)^30 * (rho i : ℝ)^2 ≤ (slot refLedger.roots i.val : ℝ) * 4^34 :=
    by exact_mod_cast rootCheck i
  by simpa only [root_value,← mul_div_assoc,Ledger.rawRoot] using
       (div_le_iff₀ (by norm_num : (0:ℝ)<4^34)).mpr h

end T22.Labelled.Factory
