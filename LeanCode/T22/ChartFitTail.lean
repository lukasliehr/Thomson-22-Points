import T22.ChartFitBound
import T22.LocalWeakAccurate
import T22.LocalAngleAccurate
import T22.MomentAngleExpr
import T22.RankKronecker

/-! Removing all terms outside a smaller cube of Chebyshev indices
costs at most their combined numerator mass. Use one such estimate
for a whole face class including every rotation and subdivision. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open Finset CAP CAP.Wsos
open Strong.Model (sumN sumN_eq)
open Moment.Theta.Symbolic (polys polys_eval total total_value)
open Rank.Symbolic.Poly (Expr const const_value)

structure Source where
  m : ℕ
  c : ℕ → ℕ → ℕ → ℤ

def mainAngle : Source := ⟨11,Strong.Model.num⟩
def inserted (p : Bool) : Source := ⟨17,Weak.Model.num p⟩
def up (d : Fin 3) : Source := ⟨12, Height.num d⟩

def Source.val (a : Source) (n : ℕ) (x y z : ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
    (a.c i j k:ℝ)*tV x i*tV y j*tV z k

def Source.model (a : Source) (x y z : ℝ) := a.val a.m x y z / 2^52

def Source.tail (a : Source) (n : ℕ) :=
  sumN (fun i => sumN (fun j => sumN (fun k =>
    if i < n ∧ j < n ∧ k < n then 0 else (a.c i j k).natAbs) a.m) a.m) a.m

theorem short_sum {n m : ℕ} (h : n ≤ m) (f : ℕ → ℝ) :
    ∑ i ∈ range m, (if i < n then f i else 0) = ∑ i ∈ range n, f i := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  rw [mem_filter,mem_range,mem_range]
  omega

theorem crop (a : Source) {n : ℕ} (h : n ≤ a.m) (x y z : ℝ) :
    a.val n x y z = ∑ i ∈ range a.m, ∑ j ∈ range a.m, ∑ k ∈ range a.m,
      if i < n ∧ j < n ∧ k < n then (a.c i j k:ℝ) * tV x i * tV y j * tV z k else 0 := by
  unfold Source.val
  rw [← short_sum h]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i < n
  · rw [if_pos hi,← short_sum h]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j < n
    · simp only [hi,hj,true_and,if_true, short_sum h]
    · simp [hj]
  · simp [hi]

theorem discarded (a : Source) {n : ℕ} (h : n ≤ a.m)
    {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |a.val a.m x y z - a.val n x y z| ≤ a.tail n := by
  rw [crop a h]
  simp only [Source.val, Source.tail,sumN_eq,Nat.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)))
  by_cases e : i < n ∧ j < n ∧ k < n
  · simp [e]
  · rw [if_neg e,if_neg e, sub_zero,abs_mul,abs_mul,abs_mul]
    have cap : |(a.c i j k:ℝ)| = ((a.c i j k).natAbs:ℝ) := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    rw [cap]
    exact (mul_le_of_le_one_right (by positivity) (abs_tV_le hz k)).trans
      ((mul_le_of_le_one_right (by positivity) (abs_tV_le hy j)).trans
        (mul_le_of_le_one_right (by positivity) (abs_tV_le hx i)))

def series (a : Source) (n : ℕ) (p q r : Fin 3) : Expr :=
  total (fun i => (total (fun j =>
    (total (fun k => const (a.c i j k) * (polys (.var r) k).1) n) *
    (polys (.var q) j).1) n) * (polys (.var p) i).1) n

theorem series_val (a : Source) (n : ℕ) (p q r : Fin 3) (x y z : ℝ) :
    (series a n p q r).value x y z = a.val n (![x,y,z] p) (![x,y,z] q) (![x,y,z] r) := by
  simp only [series, Source.val, total_value, Expr.v_mul,const_value,
    (polys_eval _ x y z _).1,Expr.v_var,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end T22.Price.Chart.Fit.Lift
