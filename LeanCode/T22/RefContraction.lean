import T22.RefDot

noncomputable section
namespace T22.Labelled.Fast
open Finset MvPolynomial Factory T22.Labelled.Kronecker

theorem product_sum {A : Type} [CommRing A] (n : ℕ)
    (a b : Fin 106 → ℕ → A) :
    (∑ r, (∑ d ∈ range n, a r d) * (∑ e ∈ range n, b r e)) =
      ∑ d ∈ range n, ∑ e ∈ range n, ∑ r, a r d * b r e :=
  calc
    _ = ∑ r, ∑ d ∈ range n, ∑ e ∈ range n, a r d * b r e :=
      by simp only [sum_mul]; simp only [mul_sum]
    _ = ∑ d ∈ range n, ∑ r, ∑ e ∈ range n, a r d * b r e := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem sum_product (a b : ℕ → ℤ) (x y : Poly) :
    (∑ r : Fin 106, (C ((a r.val : ℝ) / 2^34) * x) * (C ((b r.val : ℝ) / 2^34) * y)) =
      C ((↑(∑ i ∈ range 106, a i * b i) : ℝ) / 4^34) * x * y :=
  have h : (4:ℝ)^34 = 2^34 * 2^34 := by norm_num
  have e (r : Fin 106) :
      (C ((a r.val : ℝ) / 2^34) * x) * (C ((b r.val : ℝ) / 2^34) * y) =
      C (((a r.val : ℝ) * b r.val) / 4^34) * x * y := by
    rw [h,← div_mul_div_comm, map_mul]; ring
  by rw [← Fin.sum_univ_eq_sum_range (fun i => a i*b i) 106]
     simp only [e,Int.cast_sum,Int.cast_mul,sum_div,map_sum,sum_mul]

theorem feature_poly {i j : Label} (h : i ≠ j) (k : Fin 6) (a : Fin 106) (U : Poly) :
    plug ((factor rootFeatures i k).feature j a) U =
    ∑ d ∈ range (6-k.val),
      C ((y i k j a d : ℝ)/2^34) * (plug (normCoord (band i j).segment.prod) U)^d :=
  by simp only [factor,if_neg h,rootFeatures,plug,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
       Polynomial.eval₂_C,Polynomial.eval₂_pow,band,Reference.segment]

theorem num_eq {i j h : Label} (k : Fin 6) (d e : ℕ)
    {a b : Row} (ha : Good (yWord i k j) d a) (hb : Good (yWord i k h) e b) (x v : Poly) :
    (∑ r : Fin 106, (C ((y i k j r d : ℝ)/2^34)*x) *
      (C ((y i k h r e : ℝ)/2^34)*v)) =
      C ((dot a b : ℝ)/4^34)*x*v :=
  by rw [dot_correct ha hb]
     exact sum_product (fun r => signed 48 (yWord i k j) (6*r + d))
       (fun r => signed 48 (yWord i k h) (6*r + e)) x v

end T22.Labelled.Fast
