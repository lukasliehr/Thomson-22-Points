import T22.ChartSideScalar
import T22.ChartSidePacked

namespace T22.Price.Chart.Fit.Side
noncomputable section
open Finset
set_option exponentiation.threshold 16000

theorem linear (w r : Bool) (i : ℕ) (u : ℝ) :
    bern u (line w r i) = M * coord w r i u := by
  simp only [bern,eval₁,line_eq]
  norm_num [basis,Fin.sum_univ_succ,Nat.choose,coord]
  ring

theorem unit (u : ℝ) : bern u plain = 1 := by
  simp [bern,plain,eval₁,sum_one]

theorem factorized (u v t : ℝ) (p : Plane) :
    eval u v t (fun a b c => (p.value a b c:ℝ)) =
    bern u p.f * bern v p.g * bern t p.h := by
  unfold bern eval eval₁
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,mul_sum _ _ (basis u a * (p.f a:ℝ)),sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [Plane.value,Nat.cast_mul]; ring

theorem affine (d : Bool) (u : ℝ) (f g : Fin 6 → ℝ) :
    eval₁ u (fun a => combine d (f a) (g a) / M) =
      combine d (eval₁ u f) (eval₁ u g) / M := by
  cases d <;> simp only [eval₁,combine,Bool.false_eq_true,if_false,if_true,
    ←mul_div_assoc,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_div]

theorem err₁ {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    {f g : Fin 6 → ℝ} (h : ∀ i, |f i-g i| ≤ 5) :
    |eval₁ u f - eval₁ u g| ≤ 5 := by
  simp only [eval₁,←sum_sub_distrib,←mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans
    (show ∑ i, basis u i * 5 ≤ 5 from by rw [←sum_mul,sum_one,one_mul]))
  rw [abs_mul,abs_of_nonneg (basis_nn hu i)]
  exact mul_le_mul_of_nonneg_left (h i) (basis_nn hu i)

variable {u v t : ℝ} {w : Bool} {i j k : ℕ}
def raw (w : Bool) (i j k : ℕ) (u v t : ℝ) (r : Fin 12) :=
  eval u v t (fun a b c => (tensor w i j k a b c r:ℝ))

theorem close {d : Bool} {p q : Plane} {r : Fin 12} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : Fits p) (hq : Fits q) (ok : test d p q (column w i j k r) = true) :
    |raw w i j k u v t r -
      combine d (bern u p.f * bern v p.g * bern t p.h)
        (bern u q.f * bern v q.g * bern t q.h) / M| ≤ 5 := by
  have h : column w i j k r < 2^(64*216) := CAP.slot_lt 13824 _ _
  have h' (a b c : Fin 6) :
      |(tensor w i j k a b c r:ℝ) - combine d (p.value a b c) (q.value a b c) / M| ≤ 5 := by
    simpa only [tensor,addr,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
      using read h hp hq ok a b c
  have hs := err₁ hu fun a => err₁ hv fun b => err₁ ht fun c => h' a b c
  simp only [affine] at hs
  rw [← factorized,← factorized]
  exact hs

theorem trial_ok (hi : i < count w false) (hj : j < count false w) (hk : k < count false w)
    (d : Bool) : trial w i j k d = true := by
  have c : cells w i = true := by cases w; exact strong ⟨i,hi⟩; exact weak ⟨i,hi⟩
  have e := Bool.and_eq_true_iff.mp ((CAP.Enum.allBelow_iff _ _).mp
    ((CAP.Enum.allBelow_iff _ _).mp c j hj) k hk)
  cases d; exact e.1; exact e.2

theorem small {w r u v : Bool} {i j : ℕ} (hi : i < count w r) (hj : j < count u v)
    (d : Bool) (a b : Fin 6) : coeff w r i d a * line u v j b < 2^53 :=
  (Nat.mul_le_mul (Nat.le_of_lt ((valid hi d).2.1 a).2) ((valid hj d).1 b)).trans_lt (by decide)

end
end T22.Price.Chart.Fit.Side
