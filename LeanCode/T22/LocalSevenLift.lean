import T22.LocalSevenKernel

/-! In degree five, the normalized monomials have denominators
dividing ten in the Bernstein basis. This yields a shared scaling
after the affine change of variable. -/
noncomputable section
namespace T22.Seven
open Finset Price.Chart.Fit
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def rayVal (s : Ray) (u : ℝ) := (s.a : ℝ) + s.b*u

theorem ray_eq (w r : Bool) (i : ℕ) (u : ℝ) :
    rayVal (ray w r i) u = M * coord w r i u := by
  cases w <;> cases r <;>
    norm_num [rayVal,ray,M,coord,Nat.add_eq,Nat.mul_eq,Side.start,Side.step,width,lo,hi,count] <;> ring

theorem power_eq (s : Ray) (u : ℝ) (n : ℕ) (h : n ≤ 5) :
    eval₁ u (fun j => (power s n j:ℝ)) = 10 * rayVal s u ^ n := by
  interval_cases n <;> norm_num [eval₁,power,basis,Fin.sum_univ_succ,Nat.choose,rayVal] <;> ring

theorem power_ray (w r : Bool) (i : ℕ) (u : ℝ) (n : ℕ) (h : n ≤ 5) :
    eval₁ u (fun j => (power (ray w r i) n j:ℝ)) = 10 * (M*coord w r i u)^n :=
  by rw [power_eq _ _ _ h,ray_eq]

abbrev Tape (R : Type) := Fin 6 → Fin 6 → Fin 6 → R

theorem eval_times (u v t q : ℝ) (f : Tape ℝ) :
    eval u v t (fun a b c => q * f a b c) = q * eval u v t f := by
  simp only [eval,eval₁,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eval_add (u v t : ℝ) (f g : Tape ℝ) :
    eval u v t (fun a b c => f a b c + g a b c) = eval u v t f + eval u v t g := by
  simp only [eval,eval₁,mul_add,sum_add_distrib]

theorem eval_sub (u v t : ℝ) (f g : Tape ℝ) :
    eval u v t (fun a b c => f a b c - g a b c) = eval u v t f - eval u v t g := by
  simp only [eval,eval₁,mul_sub,sum_sub_distrib]

theorem eval_const (u v t q : ℝ) : eval u v t (fun _ _ _ => q) = q := by
  simp only [eval,eval₁,← sum_mul,sum_one,one_mul]

theorem eval_prod (u v t : ℝ) (f g h : Fin 6 → ℝ) :
    eval u v t (fun a b c => f a*g b*h c) = eval₁ u f * eval₁ v g * eval₁ t h := by
  unfold eval eval₁
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,mul_sum _ _ (basis u a * f a),sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  ring

variable (w : Bool) (i j k : ℕ) (u v t : ℝ)
def priced (x y z : ℝ) (e : Term) := (e.num:ℝ)/10^8 * x^e.i * y^e.j * z^e.k

private theorem scale_term (e : Term) (he : e.i+e.j+e.k ≤ 5) (X Y Z : ℝ) :
    (mult e:ℝ) * (10*(M*X)^e.i*(10*(M*Y)^e.j)*(10*(M*Z)^e.k)) = D * priced X Y Z e := by
  have H : (M:ℝ)^(5-(e.i+e.j+e.k))*(M:ℝ)^e.i*(M:ℝ)^e.j*(M:ℝ)^e.k = (M:ℝ)^5 := by
    rw [←pow_add,←pow_add,←pow_add,show 5-(e.i+e.j+e.k)+e.i+e.j+e.k = 5 by omega]
  unfold mult D priced
  push_cast
  simp only [mul_pow]
  linear_combination 1000 * (e.num:ℝ)*X^e.i*Y^e.j*Z^e.k * H

theorem mon_eval (e : Term) (he : e.i+e.j+e.k ≤ 5) :
    eval u v t (fun a b c =>
      (mon (ray w false i) (ray false w j) (ray false w k) e a b c:ℝ)) =
      D * priced (coord w false i u) (coord false w j v) (coord false w k t) e := by
  have h₁ : e.i ≤ 5 := by omega
  have h₂ : e.j ≤ 5 := by omega
  have h₃ : e.k ≤ 5 := by omega
  have single (a b c : Fin 6) :
      (mon (ray w false i) (ray false w j) (ray false w k) e a b c:ℝ) =
        (mult e:ℝ) * ((power (ray w false i) e.i a:ℝ) *
          (power (ray false w j) e.j b:ℝ) * (power (ray false w k) e.k c:ℝ)) := by
    unfold mon
    push_cast
    rfl
  simp only [single]
  rw [eval_times,eval_prod,power_ray _ _ _ _ _ h₁,power_ray _ _ _ _ _ h₂,power_ray _ _ _ _ _ h₃]
  exact scale_term e he _ _ _

theorem full_eval (l : List Term) (h : ∀ e ∈ l, e.i+e.j+e.k ≤ 5) :
    eval u v t (fun a b c => (predicted (ray w false i) (ray false w j) (ray false w k)
      l a b c:ℝ)) =
      D * value l (coord w false i u) (coord false w j v) (coord false w k t) := by
  induction l with
  | nil => simp [predicted,value,eval,eval₁]
  | cons a l ih =>
    have ha := mon_eval w i j k u v t a (h a (List.mem_cons_self ..))
    have hb := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [predicted,value,List.map_cons,List.sum_cons,Int.cast_add,eval_add,mul_add]
    exact congrArg₂ (·+·) ha hb

end T22.Seven
