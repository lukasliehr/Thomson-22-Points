import T22.PriceChartPolynomial

/-! Compute the univariate interpolation errors by integer comparisons,
without differentiating the inverse-square-root or estimating its Taylor
remainder. Degree elevation puts all columns in a common basis. -/
noncomputable section
namespace T22.Price.Chart.Edge
open Finset
set_option maxHeartbeats 1300000

def below (f g : Column) :=
  Lanes.every fun j : J => decide (f j ≤ g j)

def translated (f : F) (e : ℤ) := raised (fun i => f i + e)
def scaled (e : ℤ) (f : Column) := mix e f

def polynomial (a b : ℤ) (f : F) (k : ℕ) : Bool :=
  below (scaled (denom k) (translated f (-4))) (scaled (2^26) (num a b k)) &&
  below (scaled (2^26) (num a b k)) (scaled (denom k) (translated f 4))

def bend (a b : ℤ) (f : F) (e : ℤ) :=
  square (2*grid-2*a) (2*grid-2*b) (fun i => f i + e)

def target := mix (grid*2^52) (mon0 0 0)

def coulomb (a b : ℤ) (f : F) : Bool :=
  Lanes.every (fun i : Fin 6 => decide (0 ≤ f i)) &&
    below (bend a b f (-4)) target && below target (bend a b f 4)

def check (a b : ℤ) (g : ℕ → F) : Bool :=
  coulomb a b (g 0) && Lanes.every (fun k : Fin 11 => polynomial a b (g (k.val+1)) (k.val+1))

variable {a b : ℤ} {x y t : ℝ} {f : F} {c d : Column}
  (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1) (ht : (a:ℝ)*x+b*y=grid*t)

include hx hy in
theorem ev_le (e : below c d = true) : ev x y c ≤ ev x y d :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (of_decide_eq_true (Lanes.every_spec e j)))
    (by unfold wt; positivity)

include hs in
theorem moved (e : ℤ) (u : F) : ev x y (translated u e) = eval x y u + e :=
  by rw [translated,raised_eval,shift_eval x y hs,hs,one_pow,mul_one]

include hx hy hs ht in
theorem polynomial_bound (k : Fin 11) (e : polynomial a b f (k.val+1) = true) :
    |2^26 * basis t (k.val+1) - eval x y f| ≤ 4 :=
  let ⟨l,u⟩ := Bool.and_eq_true_iff.mp e
  have hl := ev_le hx hy l
  have hu := ev_le hx hy u
  have hp : (0:ℝ) < denom (k.val+1) :=
    by unfold denom; split <;> norm_num [grid,unit]
  by
    simp only [scaled,ev_mix,moved hs,ev_num hs ht,Int.cast_pow,Int.cast_neg,Int.cast_ofNat] at hl hu
    rw [abs_le]
    constructor
    · exact le_of_mul_le_mul_left (by linarith only [hl]) hp
    · exact le_of_mul_le_mul_left (by linarith only [hu]) hp

include hs ht in
theorem bend_eval (e : ℤ) (u : F) :
    ev x y (bend a b u e) = 12000000*(2-2*t)*(eval x y u + e)^2 := by
  rw [bend,square_eval,shift_eval x y hs]
  congr 1
  norm_num [grid] at ht ⊢
  linear_combination 24000000*hs - 2*ht

include hs in
theorem target_eval : ev x y target = 12000000*2^52 := by
  rw [target,ev_mix,mon0_eval,hs]
  norm_num [grid]

include hx hy hs ht in
theorem coulomb_bound (h : t < 1) (e : coulomb a b f = true) :
    |2^26 * (minus t)⁻¹ - eval x y f| ≤ 4 :=
  let ⟨z,u⟩ := Bool.and_eq_true_iff.mp e
  let ⟨p,l⟩ := Bool.and_eq_true_iff.mp z
  have hl := ev_le hx hy l
  have hu := ev_le hx hy u
  have hf (i : Fin 6) : 0 ≤ (f i:ℝ) := by
    exact_mod_cast (show 0 ≤ f i from of_decide_eq_true (Lanes.every_spec p i))
  have hn : 0 ≤ eval x y f := by
    have := hf 0
    have := hf 1
    have := hf 2
    have := hf 3
    have := hf 4
    have := hf 5
    unfold eval
    positivity
  have hp : 0 < 2-2*t := by linarith only [h]
  have hm : 0 < minus t := Real.sqrt_pos_of_pos hp
  have sq : minus t ^ 2 = 2-2*t := Real.sq_sqrt hp.le
  by
    rw [bend_eval hs ht,target_eval hs] at hl
    rw [bend_eval hs ht,target_eval hs] at hu
    norm_num only [Int.cast_neg,Int.cast_ofNat] at hl hu
    have lo : (eval x y f - 4)*minus t ≤ 2^26 :=
      (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
        (by rw [sq_abs,mul_pow,sq]; linarith only [hl]))
    have hi : 2^26 ≤ (eval x y f + 4)*minus t :=
      (sq_le_sq₀ (by norm_num) (by positivity)).mp
        (by rw [mul_pow,sq]; linarith only [hu])
    rw [abs_le,← div_eq_mul_inv]
    constructor
    · linarith only [(le_div_iff₀ hm).mpr lo]
    · linarith only [(div_le_iff₀ hm).mpr hi]

include hx hy hs ht in
theorem accurate {g : ℕ → F} (e : check a b g = true) (h : t < 1) (k : J) :
    |2^26 * basis t k - eval x y (g k)| ≤ 4 :=
  let ⟨c,r⟩ := Bool.and_eq_true_iff.mp e
  match k with
  | ⟨0,_⟩ => coulomb_bound hx hy hs ht h c
  | ⟨n+1,hn⟩ => polynomial_bound hx hy hs ht ⟨n,by omega⟩ (Lanes.every_spec r ⟨n,by omega⟩)

end T22.Price.Chart.Edge
