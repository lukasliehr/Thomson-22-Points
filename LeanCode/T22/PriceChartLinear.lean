import T22.PriceChartEdge
import T22.ChartFit

/-! Joint Bernstein tensors for one triangle. The twelve functions
consist of three angles and the three coordinates at each corner.
The local univariate weights include Coulomb, seven Gram columns and
four price transfers. -/
noncomputable section
namespace T22.Price.Chart.Tri
open Finset
set_option maxHeartbeats 1100000

abbrev Input := Fin 6
abbrev Index := Fin 12
abbrev Vec := Index → ℤ
abbrev Tensor (α : Type) := Input → Input → Input → α

def sum (d : Vec) (v : Index → ℝ) := ∑ i, (d i:ℝ) * v i
def loss (d E : Vec) := ∑ i, |d i| * E i
def terms (d : Vec) (y : Tensor Vec) (a b c : Input) := ∑ i, d i * y a b c i
def interp (x y z : ℝ) (u : Tensor ℤ) := Fit.eval x y z (fun a b c => (u a b c:ℝ))

theorem error {m a : ℝ} {e : ℤ} (d : ℤ) (h : |m-a| ≤ e) :
    (d:ℝ)*a - ((|d| * e:ℤ):ℝ) ≤ d*m :=
  have r := mul_le_mul_of_nonneg_left h (abs_nonneg (d:ℝ))
  have s := (abs_le.mp ((abs_mul _ _).trans_le r)).1
  by rw [Int.cast_mul,Int.cast_abs]; linarith only [s]

theorem eval_sum (x y z : ℝ) (g : Input → Input → Input → Index → ℝ) :
    Fit.eval x y z (fun a b c => ∑ i, g a b c i) =
      ∑ i, Fit.eval x y z (fun a b c => g a b c i) :=
  by
    simp only [Fit.eval,Fit.eval₁,mul_sum]
    rw [sum_comm (f := fun i a => ∑ b, ∑ c,
      Fit.basis x a * (Fit.basis y b * (Fit.basis z c * g a b c i)))]
    exact sum_congr rfl fun a _ =>
      (sum_congr rfl fun b _ => sum_comm).trans sum_comm

theorem eval_add (x y z : ℝ) (g h : Tensor ℤ) :
    interp x y z (fun a b c => g a b c + h a b c) =
      interp x y z g + interp x y z h :=
  by simp only [interp,Fit.eval,Fit.eval₁,Int.cast_add,mul_add,sum_add_distrib]

theorem eval_const (x y z : ℝ) (d : ℤ) : interp x y z (fun _ _ _ => d) = d :=
  by simp only [interp,Fit.eval,Fit.eval₁,← sum_mul,Fit.sum_one,one_mul]

theorem eval_x (x y z : ℝ) (f : Input → ℤ) :
    interp x y z (fun a _ _ => f a) = Fit.eval₁ x (fun a => (f a:ℝ)) :=
  by simp only [interp,Fit.eval,Fit.eval₁,← sum_mul,Fit.sum_one,one_mul]

theorem eval_y (x y z : ℝ) (f : Input → ℤ) :
    interp x y z (fun _ b _ => f b) = Fit.eval₁ y (fun b => (f b:ℝ)) :=
  by simp only [interp,Fit.eval,Fit.eval₁,← sum_mul,Fit.sum_one,one_mul]

theorem eval_z (x y z : ℝ) (f : Input → ℤ) :
    interp x y z (fun _ _ c => f c) = Fit.eval₁ z (fun c => (f c:ℝ)) :=
  by simp only [interp,Fit.eval,Fit.eval₁,← sum_mul,Fit.sum_one,one_mul]

theorem eval_scale (x y z : ℝ) (d : ℤ) (g : Tensor ℤ) :
    interp x y z (fun a b c => d * g a b c) = d * interp x y z g :=
  by simp only [interp,Fit.eval,Fit.eval₁,Int.cast_mul,mul_sum,mul_left_comm]

theorem budget (x y z : ℝ) (d E : Vec) (g : Tensor Vec) (v : Index → ℝ)
    (h : ∀ i, |2^26*v i - interp x y z (fun a b c => g a b c i)| ≤ (E i:ℝ)) :
    interp x y z (terms d g) - (loss d E:ℝ) ≤ 2^26 * sum d v :=
  have a : interp x y z (terms d g) =
      ∑ i, (d i:ℝ) * interp x y z (fun u w t => g u w t i) :=
    calc
      _ = ∑ i, interp x y z (fun u w t => d i * g u w t i) :=
        by simp only [interp,terms,Int.cast_sum,eval_sum]
      _ = _ := sum_congr rfl fun i _ => eval_scale _ _ _ _ _
  by
    rw [a,loss,Int.cast_sum,← sum_sub_distrib,sum,mul_sum]
    exact sum_le_sum fun i _ => (error (d i) (h i)).trans_eq (mul_left_comm _ _ _)

end T22.Price.Chart.Tri
