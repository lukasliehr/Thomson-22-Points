import T22.PriceChartMono

/-! Exact integer columns for the labelled Gram polynomials and
the four transfers on the centered interval of width 0.46. -/
noncomputable section
namespace T22.Price.Chart.Edge
open Finset Rank CAP.Wsos
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def grid : ℤ := 12000000
def origin : ℤ := 6780000
def unit : ℤ := 2760000
def denom (k : ℕ) : ℤ := if k ≤ 7 then 16*grid^7 else unit^4

def cheb (w : ℝ) : ℕ → ℝ
  | 0 => w
  | 1 => 2*w*w-1
  | 2 => w*(4*w*w-3)
  | _ => 8*w^4-8*w*w+1

def basis (t : ℝ) (k : ℕ) :=
  if k = 0 then (minus t)⁻¹ else
  if k ≤ 7 then -2 * leg k t else cheb ((t-0.565)/0.23) (k-8)

def mix (c : ℤ) (f : Column) : Column := fun j => c * f j
def plusC (f g : Column) : Column := fun j => f j + g j

def num (a b : ℤ) : ℕ → Column
  | 1 => (mix (-32*grid^6) (mon1 a b))
  | 2 => (plusC (mix (16*grid^7) (mon0 a b)) (mix (-48*grid^5) (mon2 a b)))
  | 3 => (plusC (mix (48*grid^6) (mon1 a b)) (mix (-80*grid^4) (mon3 a b)))
  | 4 => (plusC (plusC (mix (-12*grid^7) (mon0 a b)) (mix (120*grid^5) (mon2 a b))) (mix (-140*grid^3) (mon4 a b)))
  | 5 => (plusC (plusC (mix (-60*grid^6) (mon1 a b)) (mix (280*grid^4) (mon3 a b))) (mix (-252*grid^2) (mon5 a b)))
  | 6 => (plusC (plusC (plusC (mix (10*grid^7) (mon0 a b)) (mix (-210*grid^5) (mon2 a b))) (mix (630*grid^3) (mon4 a b))) (mix (-462*grid^1) (mon6 a b)))
  | 7 => (plusC (plusC (plusC (mix (70*grid^6) (mon1 a b)) (mix (-630*grid^4) (mon3 a b))) (mix (1386*grid^2) (mon5 a b))) (mix (-858*grid^0) (mon7 a b)))
  | 8 => (mix (1*unit^3) (mon1 (a-origin) (b-origin)))
  | 9 => (plusC (mix (-1*unit^4) (mon0 (a-origin) (b-origin))) (mix (2*unit^2) (mon2 (a-origin) (b-origin))))
  | 10 => (plusC (mix (-3*unit^3) (mon1 (a-origin) (b-origin))) (mix (4*unit^1) (mon3 (a-origin) (b-origin))))
  | 11 => (plusC (plusC (mix (1*unit^4) (mon0 (a-origin) (b-origin))) (mix (-8*unit^2) (mon2 (a-origin) (b-origin)))) (mix (8*unit^0) (mon4 (a-origin) (b-origin))))
  | _ => fun _ => 0

theorem ev_plus (x y : ℝ) (f g : Column) :
    ev x y (plusC f g) = ev x y f + ev x y g :=
  by simp only [ev,plusC,Int.cast_add,mul_add,sum_add_distrib]

theorem ev_mix (x y : ℝ) (c : ℤ) (f : Column) :
    ev x y (mix c f) = c * ev x y f :=
  by simp only [ev,mix,Int.cast_mul,mul_sum,mul_left_comm]

variable {a b : ℤ} {x y t : ℝ}

theorem ev_num (hs : x+y = 1) (ht : (a:ℝ)*x+b*y=grid*t) (k : Fin 11) :
    ev x y (num a b (k.val+1)) = denom (k.val+1) * basis t (k.val+1) :=
  have hu : ((a:ℝ)-origin)*x + ((b:ℝ)-origin)*y = unit*((t-0.565)/0.23) :=
    by
      norm_num [origin,unit]
      simp only [grid,Int.cast_ofNat] at ht
      linear_combination ht - 6780000*hs
  by
    fin_cases k <;> norm_num only [Fin.val_mk, Fin.reduceFinMk, Nat.reduceAdd]
    all_goals norm_num [num,ev_plus,ev_mix,mon0_eval,mon1_eval,mon2_eval,mon3_eval,mon4_eval,mon5_eval,mon6_eval,mon7_eval, hs,ht,hu,
      basis,leg,qV,qPair,Nat.factorial,denom,cheb] <;> ring

end T22.Price.Chart.Edge
