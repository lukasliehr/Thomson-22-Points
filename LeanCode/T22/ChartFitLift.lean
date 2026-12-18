import T22.ChartFit
import T22.ForceKronecker

/-! Degree elevation in all three variables. We use the homogeneous
Bernstein coordinates. Multiplication by (1+X) raises one degree
without changing the represented function on a unit interval. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open MvPolynomial Finset CAP CAP.Bernstein Force.Poly

def axis (s : Fin 3) (n : ℕ) (i : Fin 6) : Polynomial3 :=
  C (Nat.choose 5 i.val) * X s ^ i.val * (1 + X s)^(n-5)

def data (d : ℕ) (a b c : Fin 6) : ℕ :=
  slot 64 d (36*a.val+6*b.val+c.val)

def poly (n d : ℕ) : Polynomial3 :=
  ∑ a, ∑ b, ∑ c, C (data d a b c) * axis 0 n a * axis 1 n b * axis 2 n c

def mass (n : ℕ) := 2^64 * 2^(3*n)
def digits (n d : ℕ) (p : ℕ) := coeff (unpos (n+1) p) (poly n d)

theorem axis_limit {n : ℕ} (hn : 5 ≤ n) (s k : Fin 3) (a : Fin 6) :
    degreeOf k (axis s n a) ≤ if k = s then n else 0 := by
  have h : degreeOf k (1 + X s : Polynomial3) ≤ if k = s then 1 else 0 :=
    (degreeOf_add_le _ _ _).trans (by rw [degreeOf_one, degreeOf_X,zero_max])
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ((degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (degreeOf_C _ _).le (degreeOf_pow_le _ _ _)))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ h)) |>.trans ?_)
  rw [degreeOf_X]
  split_ifs <;> simp <;> omega

theorem poly_deg {n : ℕ} (hn : 5 ≤ n) (d : ℕ) :
    ∀ m ∈ (poly n d).support, ∀ k, m k < n+1 := by
  intro m hm k
  refine Nat.lt_succ_of_le ((le_degreeOf_of_mem_support k hm).trans ?_)
  unfold poly
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun c _ => ?_)
  have h0 := axis_limit hn 0 k a
  have h1 := axis_limit hn 1 k b
  have h2 := axis_limit hn 2 k c
  refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add
    ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add (degreeOf_C _ _).le h0)) h1)) h2).trans ?_)
  split_ifs <;> omega

theorem sumAxis {n : ℕ} (hn : 5 ≤ n) (s : Fin 3) :
    ∑ i, MvPolynomial.eval (fun _ => (1:ℕ)) (axis s n i) = 2^n := by
  simp only [axis,map_mul,eval_C,map_pow, eval_X,map_add,map_one,one_pow,mul_one,← sum_mul]
  rw [show (∑ i : Fin 6, Nat.choose 5 i.val) = 2 ^ 5 by decide,← pow_add,Nat.add_sub_of_le hn]

theorem digits_bound {n : ℕ} (hn : 5 ≤ n) (d p : ℕ) :
    digits n d p ≤ mass n := by
  refine (CAP.ThreePoint.coeff_le_csum (poly n d) _).trans ?_
  unfold CAP.ThreePoint.csum poly
  simp only [map_sum,map_mul,eval_C]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show data d a b c ≤ 2^64 from (slot_lt _ _ _).le)))).trans ?_
  simp only [← mul_sum,sumAxis hn,← sum_mul]
  unfold mass
  rw [show 3*n=n+n+n by omega,pow_add,pow_add]
  exact le_of_eq (by ring)

end T22.Price.Chart.Fit.Lift
