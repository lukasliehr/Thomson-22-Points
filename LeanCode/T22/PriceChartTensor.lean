import T22.PriceChartLinear

/-! One integer tensor per priced box. Subdivision need only bound its
Bernstein interpolant. All rounding budgets are paid before subdivision. -/
noncomputable section
namespace T22.Price.Chart.Tri
open Finset
set_option maxHeartbeats 1250000

structure Weight where
  a : Vec
  b : Vec
  c : Vec
  d : Vec
  fixed : ℤ

def jointError (i : Index) : ℤ := if i.val < 3 then 1100 else 810

def errorCost (g : Weight) :=
  loss g.a (fun _ => 4) + loss g.b (fun _ => 4) + loss g.c (fun _ => 4) + loss g.d jointError

def objective (g : Weight) (x y z : ℝ) :=
  (g.fixed:ℝ) + 2^26*(sum g.a (fun i => Edge.basis x i) + sum g.b (fun i => Edge.basis y i) +
    sum g.c (fun i => Edge.basis z i) + sum g.d (Fit.value x y z))

def first (w : Bool) (i : ℕ) (a : Input) (_ _ : Input) (r : Index) :=
  Edge.column w false i r a

def second (w : Bool) (j : ℕ) (_ : Input) (b : Input) (_ : Input) (r : Index) :=
  Edge.column false w j r b

def third (w : Bool) (k : ℕ) (_ _ : Input) (c : Input) (r : Index) :=
  Edge.column false w k r c

def panel (g : Weight) (w : Bool) (i j k : ℕ) : Tensor ℤ :=
  fun a b c =>
    (g.fixed - errorCost g) +
      terms g.a (first w i) a b c + terms g.b (second w j) a b c +
      terms g.c (third w k) a b c + terms g.d (Fit.tensor w i j k) a b c

variable {g : Weight} {w : Bool} {i j k : ℕ} {u v t : ℝ}

theorem weighted (hc : Fit.Accurate) (g : Weight)
    (hi : i < Fit.count w false) (hj : j < Fit.count false w) (hk : k < Fit.count false w)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp u v t (panel g w i j k) ≤ objective g
      (Fit.coord w false i u) (Fit.coord false w j v) (Fit.coord false w k t) :=
  have h₀ := budget u v t g.a (fun _ => 4) (first w i)
    (fun r => Edge.basis (Fit.coord w false i u) r) fun r => by
      simpa only [first,eval_x,Int.cast_ofNat] using Edge.bound w false i hi u hu r
  have h₁ := budget u v t g.b (fun _ => 4) (second w j)
    (fun r => Edge.basis (Fit.coord false w j v) r) fun r => by
      simpa only [second,eval_y,Int.cast_ofNat] using Edge.bound false w j hj v hv r
  have h₂ := budget u v t g.c (fun _ => 4) (third w k)
    (fun r => Edge.basis (Fit.coord false w k t) r) fun r => by
      simpa only [third,eval_z,Int.cast_ofNat] using Edge.bound false w k hk t ht r
  have h₃ := budget u v t g.d jointError (Fit.tensor w i j k)
    (Fit.value (Fit.coord w false i u) (Fit.coord false w j v) (Fit.coord false w k t)) fun r => by
      simpa only [interp,jointError,Int.cast_ite,Int.cast_ofNat] using hc w i j k hi hj hk u v t hu hv ht r
  by
    unfold panel
    rw [eval_add,eval_add,eval_add,eval_add,eval_const]
    simp only [errorCost,Int.cast_sub,Int.cast_add,objective]
    linarith only [h₀,h₁,h₂,h₃]

def Nonneg (f : Tensor ℤ) :=
  ∀ u v t, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    0 ≤ interp u v t f

theorem by_coeff {f : Tensor ℤ} (h : ∀ a b c, 0 ≤ f a b c) : Nonneg f :=
  by
    intro x y z hx hy hz
    unfold interp Fit.eval Fit.eval₁
    refine sum_nonneg fun a _ => mul_nonneg (Fit.basis_nn hx a) ?_
    refine sum_nonneg fun b _ => mul_nonneg (Fit.basis_nn hy b) ?_
    refine sum_nonneg fun c _ => mul_nonneg (Fit.basis_nn hz c) ?_
    change (0:ℝ) ≤ (f a b c:ℝ)
    exact_mod_cast h a b c

def Valid (g : Weight) (w : Bool) :=
  ∀ i j k, i < Fit.count w false → j < Fit.count false w → k < Fit.count false w →
    Nonneg (panel g w i j k)

theorem on_box (hc : Fit.Accurate) (h : Valid g w)
    (x : ℝ) (hx : x ∈ box w false) (y : ℝ) (hy : y ∈ box false w)
    (z : ℝ) (hz : z ∈ box false w) : 0 ≤ objective g x y z :=
  let ⟨i,hi,u,hu,a⟩ := Fit.cover _ _ hx
  let ⟨j,hj,v,hv,b⟩ := Fit.cover _ _ hy
  let ⟨k,hk,t,ht,c⟩ := Fit.cover _ _ hz
  by rw [a,b,c]; exact (h i j k hi hj hk u v t hu hv ht).trans (weighted hc g hi hj hk hu hv ht)

end T22.Price.Chart.Tri
