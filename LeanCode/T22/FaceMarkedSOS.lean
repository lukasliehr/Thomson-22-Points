import T22.FaceMarkedMode

/-! Endpoint squares in the appropriate contact coordinate. Every row
is represented by its integer monomial coefficients. A nonnegative
scale accounts for the orbit size and the original denominator. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Piece

structure Factors where
  bits : ℕ
  scale : ℕ
  count : ℕ
  data : ℕ

namespace Factors

variable (f : Factors)

def width (k : ℕ) := if k < 20 then 10 else 3
def shift (k : ℕ) := if k < 20 then 10*k else 200+3*(k-20)
def num (k d : ℕ) := signed f.bits f.data (shift k+d)

def lane (k : ℕ) (x : Entry) : Entry :=
  total (fun d => (rat (f.num k d) 1).times (x.power d)) (width k)

def vector (k : ℕ) (x : Poly) : Poly :=
  ∑ d ∈ range (width k), C (f.num k d : ℝ) * x^d

theorem lane_eq {x : Entry} {s : Poly} (h : Models pairLayout x s) (k : ℕ) :
    Models pairLayout (f.lane k x) (f.vector k s) :=
  Models.total (q := fun d => C (f.num k d : ℝ) * s^d)
    _ (fun d _ => ((Models.rat _ 1 (by decide)).times (h.power d)).congr (by simp))

def mult (k : ℕ) (x : Entry) : Entry :=
  if k < 10 ∨ (20 ≤ k ∧ k < 22) then (integer 1).minus x
  else if 22 ≤ k ∧ k < 25 then integer 1 else (integer 1).plus x

def weight (k : ℕ) (s : Poly) : Poly :=
  if k < 10 ∨ (20 ≤ k ∧ k < 22) then 1 - s
  else if 22 ≤ k ∧ k < 25 then 1 else 1 + s

theorem mult_eq {x : Entry} {s : Poly} (h : Models pairLayout x s) (k : ℕ) :
    Models pairLayout (mult k x) (weight k s) := by
  unfold mult weight
  split_ifs
  · exact Models.one.minus h
  · exact Models.one
  · exact Models.one.plus h

theorem weight_nonneg (k : ℕ) {v : Vector3} {s : Poly} (h : |eval v s| ≤ 1) :
    0 ≤ eval v (weight k s) := by
  unfold weight
  split_ifs <;> simp only [map_sub,map_add,map_one] <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

def calcAt (x : Entry) : Entry :=
  (rat f.scale (2^96)).times
    (total (fun k => (mult k x).times ((f.lane k x).power 2)) f.count)

def polyAt (s : Poly) : Poly :=
  C ((f.scale:ℝ)/2^96) * ∑ k ∈ range f.count, weight k s * f.vector k s ^ 2

theorem eq {x : Entry} {s : Poly} (h : Models pairLayout x s) :
    Models pairLayout (f.calcAt x) (f.polyAt s) :=
  have t : Models pairLayout (rat f.scale (2^96)) (C ((f.scale:ℝ)/2^96)) :=
    (Models.rat _ _ (by norm_num : 0 < (2:ℕ)^96)).congr
      (by simp only [Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast])
  t.times (Models.total (q := fun k => weight k s * f.vector k s ^ 2) _
    (fun k _ => (mult_eq h k).times ((f.lane_eq h k).power 2)))

theorem nonneg {v : Vector3} {s : Poly} (h : |eval v s| ≤ 1) :
    0 ≤ eval v (f.polyAt s) := by
  simp only [polyAt,map_mul,map_pow,map_sum,eval_C]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun k _ => mul_nonneg (weight_nonneg k h) (sq_nonneg _))

end Factors
end Piece
end T22.Labelled.Seal.Marked
