import T22.RankNative
import T22.LocalLabelledFactors

/-! The integer expression corresponding to the pointwise comparison. -/
noncomputable section
namespace T22.Rank.Fraction
open CAP.Wsos Finset
variable (x y z : ℝ)

def recQ (a b w : Fraction) : ℕ → Fraction × Fraction :=
  let t := w - a*b
  let u := (1-a*a)*(1-b*b)
  Nat.rec (motive := fun _ => Fraction × Fraction) (1, t)
    (fun _ p => (p.2, 2*t*p.2 - u*p.1))

theorem recQ_val (a b w : Fraction) (m : ℕ) :
    val x y z (recQ a b w m).1 = Zonal.Q m (val x y z a) (val x y z b) (val x y z w) ∧
    val x y z (recQ a b w m).2 = Zonal.Q (m+1) (val x y z a) (val x y z b) (val x y z w) := by
  induction m with
  | zero => simp [recQ, one_val, sub_val, mul_val, Zonal.Q]
  | succ m ih =>
    exact ⟨ih.2, by
      rw [Zonal.Q_step]
      simp only [show (recQ a b w (m+1)).2 = 2*(w-a*b)*(recQ a b w m).2 -
        (1-a*a)*(1-b*b)*(recQ a b w m).1 from rfl,
        sub_val, mul_val, one_val, two_val, ih.1, ih.2, sq]⟩

def cheb (t : Fraction) : ℕ → Fraction × Fraction :=
  Nat.rec (motive := fun _ => Fraction × Fraction) (1,t)
    (fun _ p => (p.2, 2*t*p.2-p.1))

theorem cheb_val (t : Fraction) (m : ℕ) :
    val x y z (cheb t m).1 = tV (val x y z t) m ∧
    val x y z (cheb t m).2 = tV (val x y z t) (m+1) := by
  induction m with
  | zero => exact ⟨one_val x y z,rfl⟩
  | succ m ih =>
    exact ⟨ih.2, by
      rw [tV]
      simp only [show (cheb t (m+1)).2 = 2*t*(cheb t m).2 - (cheb t m).1 from rfl,
        sub_val, mul_val, two_val, ih.1, ih.2]⟩

def leg (t : Fraction) : ℕ → Fraction × Fraction :=
  Nat.rec (motive := fun _ => Fraction × Fraction) (1,t)
    (fun m p => (p.2, (lit (2*m+3)*t*p.2 - lit (m+1)*p.1).divBy (m+2)))

theorem leg_val (t : Fraction) (m : ℕ) :
    val x y z (leg t m).1 = Zonal.P m (val x y z t) ∧
    val x y z (leg t m).2 = Zonal.P (m+1) (val x y z t) := by
  induction m with
  | zero => exact ⟨(one_val x y z).trans (Zonal.P_zero _).symm, (Zonal.P_first _).symm⟩
  | succ m ih =>
    exact ⟨ih.2, by
      rw [show (leg t (m+1)).2 =
        (lit (2*m+3)*t*(leg t m).2 - lit (m+1)*(leg t m).1).divBy (m+2) from rfl,
        divBy_val _ _ _ _ (by omega), sub_val, mul_val, mul_val, mul_val, lit_val, lit_val, ih.1, ih.2]
      push_cast
      exact (div_eq_iff (by positivity)).mpr ((Zonal.legendre_rec m _).symm.trans (mul_comm _ _))⟩

theorem total_range (f : ℕ → Fraction) (n : ℕ) :
    val x y z (total f n) = ∑ k ∈ range n, val x y z (f k) := by
  induction n with
  | zero => simp [total,zero_val]
  | succ n ih =>
    rw [Finset.sum_range_succ, show total f (n+1) = total f n + f n from rfl, add_val, ih]

def series (t : Fraction) (f : ℕ → ℤ) (n : ℕ) :=
  total (fun k => lit (f k) * (cheb t k).1) n

theorem series_val (t : Fraction) (f : ℕ → ℤ) (n : ℕ) :
    val x y z (series t f n) = ∑ k ∈ range n, (f k : ℝ) * tV (val x y z t) k := by
  simp only [series, total_range, mul_val, lit_val, (cheb_val _ _ _ _ _).1]

def zonals (t : Fraction) : Fraction :=
  total (fun k => (lit (Scalar.zonal k ^ 2)).divBy (2^98) * (leg t k).2) 18

theorem zonals_val (t : Fraction) :
    val x y z (zonals t) = Sides.zsumAt (val x y z t) := by
  simp only [zonals, total_range, mul_val, divBy_val _ _ _ _ (by decide : 0 < 2^98),
     lit_val, Int.cast_pow, (leg_val _ _ _ _ _).2, Nat.cast_pow, Nat.cast_ofNat, Sides.zsumAt]

def scaled (k : ℤ) (d : ℕ) :=
  let b := k*2^49 / (d : ℤ)
  if b*d = k*2^49 then (lit b).divBy (2^49) else (lit k).divBy d

theorem scaled_val (k : ℤ) {d : ℕ} (hd : 0 < d) :
    val x y z (scaled k d) = (k : ℝ) / d := by
  let b := k*2^49 / (d : ℤ)
  by_cases hb : b*d = k*2^49
  · have h : (b : ℝ) * d = k * (2:ℝ)^49 := by exact_mod_cast hb
    rw [scaled, if_pos hb, divBy_val _ _ _ _ (by decide : 0 < 2^49), lit_val,
      Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by norm_num) (by positivity)]
    exact h
  · rw [scaled, if_neg hb, divBy_val _ _ _ _ hd, lit_val]

end T22.Rank.Fraction
