import T22.FaceMarkedSpeed

/-! The univariate support can be given by one weighted square at
each endpoint. When two squares are available, certificate storage
and arithmetic depend only on the polynomial degree. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Two
open Piece Swift

def packed (f : Factors) (x : Entry) :=
  if f.count = 2 then
    (rat 1 (2^(2*f.scale))).times
      ((((integer 1).minus x).times ((vector f x 0).power 2)).plus
       (((integer 1).plus x).times ((vector f x 1).power 2)))
  else evaluate f x

def value (f : Factors) (s : Poly) :=
  if f.count = 2 then
    C ((1:ℝ)/2^(2*f.scale)) * ((1 - s) * f.vector 0 s ^ 2 + (1 + s) * f.vector 1 s ^ 2)
  else f.polyAt s

theorem packed_eq (f : Factors) {x : Entry} {s : Poly}
    (h : Models pairLayout x s) :
    Models pairLayout (packed f x) (value f s) := by
  unfold packed value
  split
  · have hd : Models pairLayout (rat 1 (2^(2*f.scale))) (C ((1:ℝ)/2^(2*f.scale))) :=
      (Models.rat _ _ (by positivity : 0 < (2:ℕ)^(2*f.scale))).congr
        (by simp only [Int.cast_one,Nat.cast_pow,Nat.cast_ofNat])
    rw [Swift.vector_eq _ _ h.1,Swift.vector_eq _ _ h.1]
    exact hd.times (((Models.one.minus h).times ((f.lane_eq h 0).power 2)).plus
      ((Models.one.plus h).times ((f.lane_eq h 1).power 2)))
  · rw [evaluate_eq _ _ h.1]
    exact f.eq h

theorem nonneg (f : Factors) {v : Vector3} {s : Poly} (h : |eval v s| ≤ 1) :
    0 ≤ eval v (value f s) := by
  unfold value
  split
  · simp only [map_mul,map_pow,map_add,map_sub,eval_C,map_one]
    obtain ⟨hl,hu⟩ := abs_le.mp h
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _))
        (mul_nonneg (by linarith only [hl]) (sq_nonneg _)))
  exact f.nonneg h

end Two
end T22.Labelled.Seal.Marked
