import T22.PriceChartFour
import T22.PriceTable

/-! Degree-eleven homogeneous coefficients suffice for all contact
columns, including both squared inequalities for the Coulomb column. -/
noncomputable section
namespace T22.Price.Chart.Edge
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev J := Fin 12
abbrev F := Fin 6 → ℤ
abbrev Column := ℕ → ℤ

def wt (x y : ℝ) (j : ℕ) : ℝ := x^(11-j) * y^j
def ev (x y : ℝ) (f : Column) := ∑ j : J, wt x y j * (f j:ℝ)
def eval (x y : ℝ) (f : F) := (1*(f 0:ℝ))*x^5*y^0 + (5*(f 1:ℝ))*x^4*y^1 + (10*(f 2:ℝ))*x^3*y^2 + (10*(f 3:ℝ))*x^2*y^3 + (5*(f 4:ℝ))*x^1*y^4 + (1*(f 5:ℝ))*x^0*y^5

theorem sum12 (f : ℕ → ℝ) : (∑ j : J, f j) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 :=
  (Fin.sum_univ_eq_sum_range f 12).trans (by norm_num [sum_range_succ])

def mon0 (_ _ : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 55
  | 3 => 165
  | 4 => 330
  | 5 => 462
  | 6 => 462
  | 7 => 330
  | 8 => 165
  | 9 => 55
  | 10 => 11
  | 11 => 1
  | _ => 0

theorem mon0_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon0 a b) = (a*x+b*y)^0 * (x+y)^11 :=
  (sum12 (fun j => wt x y j * (mon0 a b j:ℝ))).trans (by
    norm_num [wt, mon0]
    ring)

def mon1 (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => 10 * a + b
  | 2 => 45 * a + 10 * b
  | 3 => 120 * a + 45 * b
  | 4 => 210 * a + 120 * b
  | 5 => 252 * a + 210 * b
  | 6 => 210 * a + 252 * b
  | 7 => 120 * a + 210 * b
  | 8 => 45 * a + 120 * b
  | 9 => 10 * a + 45 * b
  | 10 => a + 10 * b
  | 11 => b
  | _ => 0

theorem mon1_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon1 a b) = (a*x+b*y)^1 * (x+y)^10 :=
  (sum12 (fun j => wt x y j * (mon1 a b j:ℝ))).trans (by
    norm_num [wt, mon1]
    ring)

def mon2 (a b : ℤ) : ℕ → ℤ
  | 0 => a^2
  | 1 => 9 * a^2 + 2 * a * b
  | 2 => 36 * a^2 + 18 * a * b + b^2
  | 3 => 84 * a^2 + 72 * a * b + 9 * b^2
  | 4 => 126 * a^2 + 168 * a * b + 36 * b^2
  | 5 => 126 * a^2 + 252 * a * b + 84 * b^2
  | 6 => 84 * a^2 + 252 * a * b + 126 * b^2
  | 7 => 36 * a^2 + 168 * a * b + 126 * b^2
  | 8 => 9 * a^2 + 72 * a * b + 84 * b^2
  | 9 => a^2 + 18 * a * b + 36 * b^2
  | 10 => 2 * a * b + 9 * b^2
  | 11 => b^2
  | _ => 0

theorem mon2_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon2 a b) = (a*x+b*y)^2 * (x+y)^9 :=
  (sum12 (fun j => wt x y j * (mon2 a b j:ℝ))).trans (by
    norm_num [wt, mon2]
    ring)

def mon3 (a b : ℤ) : ℕ → ℤ
  | 0 => a^3
  | 1 => 8 * a^3 + 3 * a^2 * b
  | 2 => 28 * a^3 + 24 * a^2 * b + 3 * a * b^2
  | 3 => 56 * a^3 + 84 * a^2 * b + 24 * a * b^2 + b^3
  | 4 => 70 * a^3 + 168 * a^2 * b + 84 * a * b^2 + 8 * b^3
  | 5 => 56 * a^3 + 210 * a^2 * b + 168 * a * b^2 + 28 * b^3
  | 6 => 28 * a^3 + 168 * a^2 * b + 210 * a * b^2 + 56 * b^3
  | 7 => 8 * a^3 + 84 * a^2 * b + 168 * a * b^2 + 70 * b^3
  | 8 => a^3 + 24 * a^2 * b + 84 * a * b^2 + 56 * b^3
  | 9 => 3 * a^2 * b + 24 * a * b^2 + 28 * b^3
  | 10 => 3 * a * b^2 + 8 * b^3
  | 11 => b^3
  | _ => 0

theorem mon3_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon3 a b) = (a*x+b*y)^3 * (x+y)^8 :=
  (sum12 (fun j => wt x y j * (mon3 a b j:ℝ))).trans (by
    norm_num [wt, mon3]
    ring)

def mon4 (a b : ℤ) : ℕ → ℤ
  | 0 => a^4
  | 1 => 7 * a^4 + 4 * a^3 * b
  | 2 => 21 * a^4 + 28 * a^3 * b + 6 * a^2 * b^2
  | 3 => 35 * a^4 + 84 * a^3 * b + 42 * a^2 * b^2 + 4 * a * b^3
  | 4 => 35 * a^4 + 140 * a^3 * b + 126 * a^2 * b^2 + 28 * a * b^3 + b^4
  | 5 => 21 * a^4 + 140 * a^3 * b + 210 * a^2 * b^2 + 84 * a * b^3 + 7 * b^4
  | 6 => 7 * a^4 + 84 * a^3 * b + 210 * a^2 * b^2 + 140 * a * b^3 + 21 * b^4
  | 7 => a^4 + 28 * a^3 * b + 126 * a^2 * b^2 + 140 * a * b^3 + 35 * b^4
  | 8 => 4 * a^3 * b + 42 * a^2 * b^2 + 84 * a * b^3 + 35 * b^4
  | 9 => 6 * a^2 * b^2 + 28 * a * b^3 + 21 * b^4
  | 10 => 4 * a * b^3 + 7 * b^4
  | 11 => b^4
  | _ => 0

theorem mon4_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon4 a b) = (a*x+b*y)^4 * (x+y)^7 :=
  (sum12 (fun j => wt x y j * (mon4 a b j:ℝ))).trans (by
    norm_num [wt, mon4]
    ring)

def mon5 (a b : ℤ) : ℕ → ℤ
  | 0 => a^5
  | 1 => 6 * a^5 + 5 * a^4 * b
  | 2 => 15 * a^5 + 30 * a^4 * b + 10 * a^3 * b^2
  | 3 => 20 * a^5 + 75 * a^4 * b + 60 * a^3 * b^2 + 10 * a^2 * b^3
  | 4 => 15 * a^5 + 100 * a^4 * b + 150 * a^3 * b^2 + 60 * a^2 * b^3 + 5 * a * b^4
  | 5 => 6 * a^5 + 75 * a^4 * b + 200 * a^3 * b^2 + 150 * a^2 * b^3 + 30 * a * b^4 + b^5
  | 6 => a^5 + 30 * a^4 * b + 150 * a^3 * b^2 + 200 * a^2 * b^3 + 75 * a * b^4 + 6 * b^5
  | 7 => 5 * a^4 * b + 60 * a^3 * b^2 + 150 * a^2 * b^3 + 100 * a * b^4 + 15 * b^5
  | 8 => 10 * a^3 * b^2 + 60 * a^2 * b^3 + 75 * a * b^4 + 20 * b^5
  | 9 => 10 * a^2 * b^3 + 30 * a * b^4 + 15 * b^5
  | 10 => 5 * a * b^4 + 6 * b^5
  | 11 => b^5
  | _ => 0

theorem mon5_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon5 a b) = (a*x+b*y)^5 * (x+y)^6 :=
  (sum12 (fun j => wt x y j * (mon5 a b j:ℝ))).trans (by
    norm_num [wt, mon5]
    ring)

def mon6 (a b : ℤ) : ℕ → ℤ
  | 0 => a^6
  | 1 => 5 * a^6 + 6 * a^5 * b
  | 2 => 10 * a^6 + 30 * a^5 * b + 15 * a^4 * b^2
  | 3 => 10 * a^6 + 60 * a^5 * b + 75 * a^4 * b^2 + 20 * a^3 * b^3
  | 4 => 5 * a^6 + 60 * a^5 * b + 150 * a^4 * b^2 + 100 * a^3 * b^3 + 15 * a^2 * b^4
  | 5 => a^6 + 30 * a^5 * b + 150 * a^4 * b^2 + 200 * a^3 * b^3 + 75 * a^2 * b^4 + 6 * a * b^5
  | 6 => 6 * a^5 * b + 75 * a^4 * b^2 + 200 * a^3 * b^3 + 150 * a^2 * b^4 + 30 * a * b^5 + b^6
  | 7 => 15 * a^4 * b^2 + 100 * a^3 * b^3 + 150 * a^2 * b^4 + 60 * a * b^5 + 5 * b^6
  | 8 => 20 * a^3 * b^3 + 75 * a^2 * b^4 + 60 * a * b^5 + 10 * b^6
  | 9 => 15 * a^2 * b^4 + 30 * a * b^5 + 10 * b^6
  | 10 => 6 * a * b^5 + 5 * b^6
  | 11 => b^6
  | _ => 0

theorem mon6_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon6 a b) = (a*x+b*y)^6 * (x+y)^5 :=
  (sum12 (fun j => wt x y j * (mon6 a b j:ℝ))).trans (by
    norm_num [wt, mon6]
    ring)

def mon7 (a b : ℤ) : ℕ → ℤ
  | 0 => a^7
  | 1 => 4 * a^7 + 7 * a^6 * b
  | 2 => 6 * a^7 + 28 * a^6 * b + 21 * a^5 * b^2
  | 3 => 4 * a^7 + 42 * a^6 * b + 84 * a^5 * b^2 + 35 * a^4 * b^3
  | 4 => a^7 + 28 * a^6 * b + 126 * a^5 * b^2 + 140 * a^4 * b^3 + 35 * a^3 * b^4
  | 5 => 7 * a^6 * b + 84 * a^5 * b^2 + 210 * a^4 * b^3 + 140 * a^3 * b^4 + 21 * a^2 * b^5
  | 6 => 21 * a^5 * b^2 + 140 * a^4 * b^3 + 210 * a^3 * b^4 + 84 * a^2 * b^5 + 7 * a * b^6
  | 7 => 35 * a^4 * b^3 + 140 * a^3 * b^4 + 126 * a^2 * b^5 + 28 * a * b^6 + b^7
  | 8 => 35 * a^3 * b^4 + 84 * a^2 * b^5 + 42 * a * b^6 + 4 * b^7
  | 9 => 21 * a^2 * b^5 + 28 * a * b^6 + 6 * b^7
  | 10 => 7 * a * b^6 + 4 * b^7
  | 11 => b^7
  | _ => 0

theorem mon7_eval (a b : ℤ) (x y : ℝ) :
    ev x y (mon7 a b) = (a*x+b*y)^7 * (x+y)^4 :=
  (sum12 (fun j => wt x y j * (mon7 a b j:ℝ))).trans (by
    norm_num [wt, mon7]
    ring)

def raised (f : F) : ℕ → ℤ
  | 0 => 1*f 0
  | 1 => 6*f 0 + 5*f 1
  | 2 => 15*f 0 + 30*f 1 + 10*f 2
  | 3 => 20*f 0 + 75*f 1 + 60*f 2 + 10*f 3
  | 4 => 15*f 0 + 100*f 1 + 150*f 2 + 60*f 3 + 5*f 4
  | 5 => 6*f 0 + 75*f 1 + 200*f 2 + 150*f 3 + 30*f 4 + 1*f 5
  | 6 => 1*f 0 + 30*f 1 + 150*f 2 + 200*f 3 + 75*f 4 + 6*f 5
  | 7 => 5*f 1 + 60*f 2 + 150*f 3 + 100*f 4 + 15*f 5
  | 8 => 10*f 2 + 60*f 3 + 75*f 4 + 20*f 5
  | 9 => 10*f 3 + 30*f 4 + 15*f 5
  | 10 => 5*f 4 + 6*f 5
  | 11 => 1*f 5
  | _ => 0

theorem raised_eval (f : F) (x y : ℝ) :
    ev x y (raised f) = eval x y f * (x+y)^6 :=
  (sum12 (fun j => wt x y j * (raised f j:ℝ))).trans (by
    norm_num [wt, raised, eval]
    ring)

def square (a b : ℤ) (f : F) : ℕ → ℤ
  | 0 => a*1*f 0*f 0
  | 1 => a*10*f 0*f 1 + b*1*f 0*f 0
  | 2 => a*20*f 0*f 2 + a*25*f 1*f 1 + b*10*f 0*f 1
  | 3 => a*20*f 0*f 3 + a*100*f 1*f 2 + b*20*f 0*f 2 + b*25*f 1*f 1
  | 4 => a*10*f 0*f 4 + a*100*f 1*f 3 + a*100*f 2*f 2 + b*20*f 0*f 3 + b*100*f 1*f 2
  | 5 => a*2*f 0*f 5 + a*50*f 1*f 4 + a*200*f 2*f 3 + b*10*f 0*f 4 + b*100*f 1*f 3 + b*100*f 2*f 2
  | 6 => a*10*f 1*f 5 + a*100*f 2*f 4 + a*100*f 3*f 3 + b*2*f 0*f 5 + b*50*f 1*f 4 + b*200*f 2*f 3
  | 7 => a*20*f 2*f 5 + a*100*f 3*f 4 + b*10*f 1*f 5 + b*100*f 2*f 4 + b*100*f 3*f 3
  | 8 => a*20*f 3*f 5 + a*25*f 4*f 4 + b*20*f 2*f 5 + b*100*f 3*f 4
  | 9 => a*10*f 4*f 5 + b*20*f 3*f 5 + b*25*f 4*f 4
  | 10 => a*1*f 5*f 5 + b*10*f 4*f 5
  | 11 => b*1*f 5*f 5
  | _ => 0

theorem square_eval (a b : ℤ) (f : F) (x y : ℝ) :
    ev x y (square a b f) = (a*x+b*y) * (eval x y f)^2 :=
  (sum12 (fun j => wt x y j * (square a b f j:ℝ))).trans (by
    norm_num [wt,square,eval]
    ring)

theorem shift_eval (x y : ℝ) (h : x+y=1) (f : F) (c : ℤ) :
    eval x y (fun i => f i + c) = eval x y f + c :=
  calc
    _ = eval x y f + (x+y)^5*c := by simp only [eval,Int.cast_add]; ring
    _ = _ := by rw [h,one_pow,one_mul]

end T22.Price.Chart.Edge
