import T22.PriceCalPacked
import T22.RankCalData

/-! Apply the calibrated chord bank to all pair types. Every packed
comparison checks both the type key and the interval identifier. -/
noncomputable section
namespace T22.Price.Cal
open Rank Finset CAP

structure Bank : Prop where
  widths {k d : ℕ} : present k d = true → Good (basis d) (extra k d)
  cover {v : Scalar.Kind} {z : TypeKey} {r t : ℝ}
    (hv : v.valid) (hz : z.admissible)
    (hp : present v.key z.index = true) (ht : t ∈ Set.Icc z.lower z.upper)
    (hr : 0 < r) (he : r^2 = 2-2*t) :
    ∃ s, Nonempty (Table v r (fun j i => val ((basis z.index).p i) (row s j))
      (fun j => val (basis z.index).q (row s j))
      (fun j => extraVal (extra v.key z.index) (row s j)))

def constant : ℤ := -62913088177

theorem strict_base :
    constant*2^98*100000000 ≤ 2^40 *
      ((1540*Scalar.C₀*2^49-22*Scalar.zsum)*100000000-18528753615*2^98) :=
  by decide +kernel

theorem const_le : (constant:ℝ) / 2^40 ≤ Scalar.base ceiling :=
  have h := (Int.cast_le (R := ℝ)).mpr strict_base
  by
    push_cast at h
    unfold Scalar.base ceiling
    linarith only [h]

def rowOK (v : Scalar.Kind) (z : TypeKey) (g : Fin 7 → ℤ) (x : ℤ) :=
  present v.key z.index && check g x (basis z.index) (extra v.key z.index)

variable {v : Scalar.Kind} {z : TypeKey} {r t : ℝ} {g : Fin 7 → ℤ} {x : ℤ}

theorem local_bound (bank : Bank) (hv : v.valid) (hz : z.admissible) (ok : rowOK v z g x = true)
    (ht : t ∈ Set.Icc z.lower z.upper) (hr : 0 < r) (he : r^2 = 2-2*t) :
    (x:ℝ)/2^56 ≤ r⁻¹ + 3 * Direct.amount v t - 2 * (∑ i, (g i:ℝ)*leg (i.val+1) t) / 2^30 :=
  let ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp ok
  let ⟨s,⟨T⟩⟩ := bank.cover hv hz hp ht hr he
  have hu := Cal.price_le T g (m := x) hr fun j => sound (bank.widths hp) hc (row s j)
  by simpa only [show 1-r^2/2=t by linarith only [he]] using hu

structure Valid (q : ℕ) (w : Record) : Prop where
  pos : 0 ≤ w.A ∧ 0 ≤ w.B ∧ 0 ≤ w.C
  pair : ∀ i j, i < j → ∀ z : TypeKey, z.allowed q i j →
    (kind q i j).valid ∧ rowOK (kind q i j) z (fun k => gram w.F k i j) (w.cost i j z) = true
  star : ∀ i s, Star.allowed q i s → w.minStar i ≤ w.localCost q i s
  total : 18528753615*2^56 < 100000000*(w.total + 3*2^16*constant)

theorem calibrated (bank : Bank) {w : Record} {q : ℕ} (hw : Valid q w) : Calibrated q w.sheet :=
  have pos : Positive w.sheet.prices :=
    ⟨div_nonneg (Int.cast_nonneg hw.pos.1) (by norm_num),
     div_nonneg (Int.cast_nonneg hw.pos.2.1) (by norm_num),
     div_nonneg (Int.cast_nonneg hw.pos.2.2) (by norm_num)⟩
  have stars : StarCheck q w.sheet := ⟨pos,fun i s hs =>
    (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr (hw.star i s hs))
      (show (0:ℝ) ≤ 2^30 by norm_num)).trans_eq (star_scaled w q i s).symm⟩
  have ht : 18528753615*(2:ℝ)^56 < 100000000*(w.total + (3:ℝ)*2^16*constant) := by
    exact_mod_cast hw.total
  have hu : ceiling < w.sheet.total + 3 * Scalar.base ceiling := by
    rw [total_scaled]
    unfold ceiling at *
    linarith only [ht, show (constant:ℝ)/2^40 ≤ Scalar.base 185.28753615 from const_le]
  ⟨stars,fun i j hij z hz _ _ ht hr e =>
    have a := hw.pair i j hij z hz
    (cost_scaled w i j z).trans_le (local_bound bank a.1 hz.1 a.2 ht hr e),hu⟩

end T22.Price.Cal
