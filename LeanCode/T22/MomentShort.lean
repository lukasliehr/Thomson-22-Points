import T22.MomentCoefficients
import T22.MomentBands

/-! Aggregate the 80 higher-order coefficients into one exact debit.
The even and odd qx conventions use the same twenty lower slots.
For a degree-17 box the last two of these also cost their full value. -/
noncomputable section
namespace T22.Moment.Transform
open CAP Finset

structure Price where
  width : ℕ
  den : ℕ
  front : ℕ
  tail : ℕ

def Price.value (f : Price) (z : ℝ) (d : ℕ) :=
  ev 20 (slot f.width f.front) (truncated z d) - (f.tail:ℝ)

def checked (a b : ℕ) (f : Price) : Prop :=
  a ≤ b ∧ 0 < b ∧ 99 < f.width ∧ den b 99 = f.den ∧
  10000 * f.den < mask f.width ∧
  let B := bundle f.width a b 99
  Nat.land B (mask (f.width*20)) = f.front ∧
  Nat.mod (Nat.shiftRight B (f.width*20)) (mask f.width) = f.tail

theorem pow_mod {w : ℕ} (_hw : 99 < w) (k : ℕ) :
    2^(w*k) ≡ 1 [MOD mask w] :=
  have e : 2^w ≡ 1 [MOD mask w] :=
    Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^w)).mpr
      (by rw [mask_eq]))
  by simpa only [pow_mul,one_pow] using e.pow k

theorem total_mod {w : ℕ} (hw : 99 < w) (f : Weights) :
    ∀ n, packSum w n f ≡ ∑ i ∈ range n, f i [MOD mask w]
  | 0 => by simp [Nat.ModEq]
  | n+1 =>
    have h := (total_mod hw f n).add ((pow_mod hw n).mul_left (f n))
    by simpa only [packSum,sum_range_succ,mul_one] using h

variable {a b : ℕ} {f : Price}

theorem size (h : checked a b f) : 100 * den b 99 < 2^f.width :=
  calc
    _ ≤ 10000 * f.den := Nat.mul_le_mul (by decide) h.2.2.2.1.le
    _ < mask f.width := h.2.2.2.2.1
    _ < _ := by rw [mask_eq]; exact Nat.sub_lt (by positivity) (by decide)

theorem count_tail (h : checked a b f) :
    (∑ i ∈ range 80, slot f.width (bundle f.width a b 99) (20+i)) = f.tail :=
  let v := numerators a b 99
  have bound (i : ℕ) (hi : i < 100) : v i ≤ 100 * den b 99 :=
    numerator_le h.1 _ i hi
  have low : (∑ i ∈ range 80, v (i+20)) < mask f.width :=
    calc
      _ ≤ ∑ _i ∈ range 80, 100 * den b 99 :=
        sum_le_sum fun i hi => bound _ (by have := mem_range.mp hi; omega)
      _ = 8000 * den b 99 := by simp; ring
      _ ≤ 10000 * f.den := Nat.mul_le_mul (by decide) h.2.2.2.1.le
      _ < _ := h.2.2.2.2.1
  have hh : Nat.shiftRight (bundle f.width a b 99) (f.width*20) =
      packSum f.width 80 (fun i => v (i+20)) :=
    show bundle f.width a b 99 >>> (f.width*20) = _ from
      by rw [Nat.shiftRight_eq_div_pow,bundle_eq _ _ _ _ h.2.2.1]
         exact packSum_div _ _ _ _ (by decide) fun i hi =>
           (bound _ (by omega)).trans_lt (size h)
  have eq : (∑ i ∈ range 80, v (i+20)) = f.tail :=
    calc
      _ = _ % mask f.width := (Nat.mod_eq_of_lt low).symm
      _ = (packSum f.width 80 (fun i => v (i+20))) % mask f.width :=
        ((total_mod h.2.2.1 (fun i => v (i+20)) 80).symm)
      _ = _ := (congrArg (· % mask f.width) hh.symm).trans h.2.2.2.2.2.2
  (sum_congr rfl fun i hi =>
    (read_bundle h.1 h.2.2.1 (size h) (i := 20+i) (by have := mem_range.mp hi; omega)).trans
      (congrArg v (add_comm _ _))).trans eq

theorem count_front (h : checked a b f) (i : ℕ) (hi : i < 20) :
    slot f.width (bundle f.width a b 99) i = slot f.width f.front i :=
  have e : bundle f.width a b 99 % 2^(f.width*20) = f.front :=
    (Nat.and_two_pow_sub_one_eq_mod _ _).symm.trans
      (by rw [← mask_eq]; exact h.2.2.2.2.2.1)
  (slot_mod _ _ _ _ hi).symm.trans (congrArg (fun z => slot f.width z i) e)

theorem evaluate (h : checked a b f) (x : ℝ) {d : ℕ} (hd : d < 20) :
    evaluated f.width 99 d (bundle f.width a b 99) x = f.value x d :=
  let F := slot f.width (bundle f.width a b 99)
  have high : (∑ i ∈ range 80, (F (20+i):ℝ) * truncated x d (20+i)) = -(f.tail:ℝ) :=
    calc
      _ = ∑ i ∈ range 80, -(F (20+i):ℝ) :=
        sum_congr rfl fun i _ => by simp [truncated,show ¬ 20+i ≤ d by omega]
      _ = _ := by rw [sum_neg_distrib,← Nat.cast_sum,count_tail h]
  have low : (∑ i ∈ range 20, (F i:ℝ) * truncated x d i) =
      ev 20 (slot f.width f.front) (truncated x d) :=
    sum_congr rfl fun i hi => congrArg (· * truncated x d i)
      (congrArg Nat.cast (count_front h i (mem_range.mp hi)))
  have e := sum_range_add (fun i => (F i:ℝ) * truncated x d i) 20 80
  e.trans ((congrArg₂ (· + ·) low high).trans (sub_eq_add_neg _ _).symm)

theorem price_exact {c : Box} (h : checked a b f) (hr : c.ratio = a/b)
    (t : ℝ) {d : ℕ} (hd : d < 20) :
    c.price d t = c.c * f.value (c.norm t) d / f.den :=
  (value_price h.1 h.2.1 h.2.2.1 (size h) hr t d).trans
    (by rw [evaluate h _ hd,h.2.2.2.1])

end T22.Moment.Transform
