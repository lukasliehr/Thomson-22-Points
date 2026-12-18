import T22.RefNumbers
import CAP.Wsos.Lists

/-! Exact Chebyshev remainder rows. The magnitudes occupy unsigned
slots. Sign bits and a common denominator recover every coefficient.
Lean4CAP sums the magnitudes in the kernel before the final comparison. -/
noncomputable section
namespace T22.Labelled

structure Residual where
  width : ℕ
  den : ℕ
  pos : ℕ
  neg : ℕ
  signs : ℕ
  mags : ℕ
  bill : ℕ
  lo : ℕ

namespace Residual

def mass (r : Residual) (n : ℕ) : ℕ :=
  CAP.Wsos.dsum r.width (CAP.mask r.width) n r.mags 0

def value (r : Residual) (k : ℕ) : ℝ :=
  let a : ℝ := (CAP.slot r.width r.mags k : ℝ) / r.den
  if CAP.slot 1 r.signs k = 1 then -a else a

def rem (r : Residual) {n : ℕ} (p : Fin n → Fin 3 → ℕ) : Remainder :=
  ⟨((r.pos : ℝ) - r.neg)/r.den, n, p, fun k => r.value k.val⟩

theorem abs_value (r : Residual) (k : ℕ) :
    |r.value k| = (CAP.slot r.width r.mags k : ℝ) / r.den :=
  have h : 0 ≤ (CAP.slot r.width r.mags k : ℝ) / r.den := by positivity
  by simp [value,apply_ite abs,abs_of_nonneg h]

theorem mass_cast (r : Residual) (n : ℕ) :
    (r.mass n : ℝ) = ∑ k : Fin n, (CAP.slot r.width r.mags k.val : ℝ) :=
  have h : r.mass n = ∑ k : Fin n, CAP.slot r.width r.mags k.val :=
    (CAP.Wsos.dsum_eq r.width n r.mags 0).trans
      ((zero_add _).trans (Fin.sum_univ_eq_sum_range (CAP.slot r.width r.mags) n).symm)
  by rw [h,Nat.cast_sum]

theorem floor_eq (r : Residual) {n : ℕ} (p : Fin n → Fin 3 → ℕ) :
    (r.rem p).floor = ((r.pos : ℝ) - (r.neg + (r.mass n : ℝ))) / r.den :=
  by simp only [Remainder.floor,rem,abs_value,← Finset.sum_div,← sub_div,
    r.mass_cast,sub_add_eq_sub_sub]
     rfl

def tripleOK (r : Residual) : Bool :=
  Nat.blt 0 r.den &&
  Nat.ble (r.bill * r.den + 10^30 * (r.neg + r.mass 285)) (2^127 * r.den + 10^30 * r.pos)

def pairOK (r : Residual) : Bool :=
  Nat.blt 0 r.den &&
  Nat.ble (10^30 * 2^60 * (r.neg + r.mass 21))
    (10^30 * 2^60 * r.pos + r.bill * r.den * r.lo)

theorem triple_floor {r : Residual} (h : r.tripleOK = true) (p : Fin 285 → Fin 3 → ℕ) :
    (r.bill : ℝ) - 2^127 ≤ 10^30 * (r.rem p).floor :=
  have h₀ := Bool.and_eq_true_iff.mp h
  have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr (Nat.blt_eq.mp h₀.1)
  have hb : (r.bill : ℝ) * r.den + 10^30 * (r.neg + (r.mass 285 : ℝ)) ≤
      2^127 * r.den + 10^30 * (r.pos : ℝ) := by exact_mod_cast Nat.ble_eq.mp h₀.2
  have hx : ((r.bill : ℝ) - 2^127) * r.den ≤
      10^30 * ((r.pos : ℝ) - (r.neg + (r.mass 285 : ℝ))) := by linarith only [hb]
  by simpa only [r.floor_eq,← mul_div_assoc] using (le_div_iff₀ hd).mpr hx

theorem pair_floor {r : Residual} (h : r.pairOK = true) (p : Fin 21 → Fin 3 → ℕ)
    {l : ℝ} (hl : 0 < l) (he : (r.lo : ℝ) / 2^60 = l) :
    10^30 * loss (r.rem p).floor l ≤ (r.bill : ℝ) :=
  have h₀ := Bool.and_eq_true_iff.mp h
  have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr (Nat.blt_eq.mp h₀.1)
  have hb : (10:ℝ)^30 * 2^60 * (r.neg + (r.mass 21 : ℝ)) ≤
      10^30 * 2^60 * r.pos + (r.bill : ℝ) * r.den * r.lo :=
    by exact_mod_cast Nat.ble_eq.mp h₀.2
  have hx : -((r.pos : ℝ) - (r.neg + (r.mass 21 : ℝ))) ≤
      ((r.bill : ℝ) * ((r.lo : ℝ) / 2^60) / 10^30) * r.den := by linarith only [hb]
  have hh : -(r.rem p).floor ≤ (r.bill : ℝ) * l / 10^30 :=
    by simpa only [floor_eq,← neg_div,he] using (div_le_iff₀ hd).mpr hx
  have hu := max_le (by positivity : (0:ℝ) ≤ (r.bill : ℝ) * l / 10^30) hh
  have ht : (10:ℝ)^30 * max 0 (-(r.rem p).floor) ≤ (r.bill : ℝ) * l :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (by norm_num : (0:ℝ)<10^30)).mp hu)
  by simpa only [loss,← mul_div_assoc] using (div_le_iff₀ hl).mpr ht

end Residual
end T22.Labelled
