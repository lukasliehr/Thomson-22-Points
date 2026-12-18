import T22.MomentWalk

/-! Common integral denominator for all 100 coefficients of a pair.
The walk already supplies the denominator 2ⁿ for the Chebyshev change
of basis. Each new coefficient therefore uses 4*(n+1)*b at step n. -/
noncomputable section
namespace T22.Moment.Transform
open CAP Finset

def factor (b n : ℕ) := 4 * (n+1) * b

def den (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => factor b n * den b n

def num (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1) * a * num a n

def numerators (a b : ℕ) : ℕ → Weights
  | 0 => walk 0
  | n+1 => fun j =>
      factor b n * (if j < n+1 then numerators a b n j else 0) + num a (n+1) * walk (n+1) j

def bundle (w a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.add (Nat.mul (factor b n) (bundle w a b n))
      (Nat.mul (num a (n+1)) (packed w (n+1)))

theorem bundle_eq (w a b : ℕ) :
    ∀ n, n < w → bundle w a b n = packSum w (n+1) (numerators a b n)
  | 0,_ => by simp [bundle,numerators,walk,packSum]
  | n+1,h => by
    rw [bundle,numerators,packSum_add,packSum_mul,packSum_mul,high_zero,
      packed_eq w (n+1) h,bundle_eq w a b n (Nat.lt_of_succ_lt h)]
    rfl

theorem den_pos {b : ℕ} (hb : 0 < b) : ∀ n, 0 < den b n
  | 0 => Nat.one_pos
  | n+1 => mul_pos (by unfold factor; positivity) (den_pos hb n)

theorem contribution_le {a b : ℕ} (hab : a ≤ b) :
    ∀ n, num a n * 2^n ≤ den b n
  | 0 => le_rfl
  | n+1 =>
    have hs : (2*n+1)*a*2 ≤ factor b n :=
      calc
        _ ≤ (2*n+1)*b*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab)
        _ ≤ _ := by unfold factor; nlinarith
    calc
      _ = ((2*n+1)*a*2)*(num a n*2^n) := by rw [num,pow_succ]; ring
      _ ≤ den b (n+1) := Nat.mul_le_mul hs (contribution_le hab n)

theorem numerator_le {a b : ℕ} (hab : a ≤ b) :
    ∀ n i, i < n+1 → numerators a b n i ≤ (n+1) * den b n
  | 0,i,hi => (walk_le 0 i hi).trans (by simp [den])
  | n+1,i,hi =>
    have bound : (if i < n+1 then numerators a b n i else 0) ≤ (n+1)*den b n :=
      if h : i < n+1 then (if_pos h).trans_le (numerator_le hab n i h)
      else (if_neg h).trans_le (Nat.zero_le _)
    have addend := (Nat.mul_le_mul_left (num a (n+1)) (walk_le (n+1) i hi)).trans
      (contribution_le hab (n+1))
    calc
      _ ≤ factor b n * ((n+1) * den b n) + den b (n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ bound) addend
      _ = _ := by rw [den]; ring

theorem read_bundle {w a b n : ℕ} (hab : a ≤ b) (hn : n < w)
    (hsize : (n+1) * den b n < 2^w) {i : ℕ} (hi : i < n+1) :
    slot w (bundle w a b n) i = numerators a b n i :=
  (congrArg (fun v => slot w v i) (bundle_eq w a b n hn)).trans
    (slot_packSum _ _ _ (fun j hj => (numerator_le hab n j hj).trans_lt hsize) i hi)

theorem coeff_eq (a : ℕ) {b : ℕ} (hb : 0 < b) : ∀ n,
    (den b n:ℝ) * coeff n * ((a:ℝ)/b)^n = (num a n:ℝ) * 2^n
  | 0 => by simp [den,num,coeff]
  | n+1 =>
    have hpos : 0 < (b:ℝ) := by exact_mod_cast hb
    calc
      _ = ((2*n+1:ℝ)*a*2) * ((den b n:ℝ) * coeff n * ((a:ℝ)/b)^n) := by
        rw [den, coeff, pow_succ, factor]
        push_cast
        field_simp
        ring
      _ = _ := by rw [coeff_eq a hb n,num, pow_succ]; push_cast; ring

theorem ev_pad (f : Weights) (n : ℕ) (v : Values) :
    ev (n+1) (fun i => if i < n then f i else 0) v = ev n f v :=
  by
    simp only [ev,sum_range_succ,lt_self_iff_false,if_false,Nat.cast_zero,zero_mul,add_zero]
    exact sum_congr rfl fun i h => by rw [if_pos (mem_range.mp h)]

theorem ev_num (a : ℕ) {b : ℕ} (hb : 0 < b) (x : ℝ) (d : ℕ) : ∀ n,
    ev (n+1) (numerators a b n) (truncated x d) =
      (den b n:ℝ) * approx (a/b) x d n
  | 0 => by simp [ev,numerators,walk,truncated,den,approx,CAP.Wsos.tV]
  | n+1 => by
    rw [numerators,ev_add,ev_mul,ev_mul,ev_pad,ev_num a hb x d n,ev_walk,
      approx]
    rw [mul_add,← mul_assoc (num a (n+1):ℝ),← coeff_eq a hb (n+1)]
    simp only [den,Nat.cast_mul,mul_assoc]

def evaluated (w n d P : ℕ) (x : ℝ) := ev (n+1) (slot w P) (truncated x d)

theorem bundle_value {w a b n : ℕ} (hab : a ≤ b) (hb : 0 < b) (hn : n < w)
    (hsize : (n+1) * den b n < 2^w) (x : ℝ) (d : ℕ) :
    evaluated w n d (bundle w a b n) x = (den b n:ℝ) * approx (a/b) x d n :=
  calc
    _ = ev (n+1) (numerators a b n) (truncated x d) :=
      sum_congr rfl fun i hi => congrArg (· * truncated x d i)
        (congrArg Nat.cast (read_bundle hab hn hsize (mem_range.mp hi)))
    _ = _ := ev_num a hb x d n

theorem value_price {w a b : ℕ} {c : Box} (hab : a ≤ b) (hb : 0 < b)
    (hn : 99 < w) (hsize : 100 * den b 99 < 2^w) (hr : c.ratio = a/b)
    (t : ℝ) (d : ℕ) :
    c.price d t = c.c * evaluated w 99 d (bundle w a b 99) (c.norm t) / den b 99 :=
  by
    rw [bundle_value hab hb hn hsize, Box.price, hr]
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (den_pos hb 99).ne')).mpr (by ring)

end T22.Moment.Transform
