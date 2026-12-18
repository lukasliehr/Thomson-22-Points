import T22.FaceSolidFloor

/-! Endpoint-weighted univariate squares in the input moment interval.
The tightened upper endpoint 0.470 corresponds to rescaling the original
coordinate at 0.475. The condition for any such affine rescaling is
checked directly on the whole normalized interval. -/
noncomputable section
namespace T22.Labelled.Seal.Solid
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

def slope (b : ℕ) := if b = 3 then 69446 else 69805

def axis (b : ℕ) : Entry :=
  ((rat (slope b) 69805).times ((variableAt pairLayout 0).plus (integer 1))).minus (integer 1)

def affine (b : ℕ) : Poly := C ((slope b : ℝ) / 69805) * (X 0 + 1) - 1

theorem axis_eq (b : ℕ) : Models pairLayout (axis b) (affine b) :=
  (((Models.rat _ _ (by decide : 0 < 69805)).times
    ((Models.variableAt 0).plus Models.one)).minus Models.one).congr
      (by simp only [Int.cast_natCast,Nat.cast_ofNat,affine])

theorem axis_range {x : Vector3} (hx : Cube x) (b : ℕ) :
    |eval x (affine b)| ≤ 1 := by
  have h := abs_le.mp (hx 0)
  simp only [affine,map_sub,map_one,map_mul,eval_C,map_add,eval_X,abs_le]
  unfold slope
  split <;> norm_num <;> constructor <;> linarith only [h.1,h.2]

def band (b w k : ℕ) : Entry :=
  total (fun d => (rat (signed 32 w (10*k+d)) (2^26)).times ((axis b).power d)) 10

def bandPoly (b w k : ℕ) : Poly :=
  ∑ d ∈ range 10, C ((signed 32 w (10*k+d) : ℝ)/2^26) * affine b ^ d

theorem band_eq (b w k : ℕ) : Models pairLayout (band b w k) (bandPoly b w k) :=
  Models.total (q := fun d => C ((signed 32 w (10*k+d) : ℝ) / 2^26) * affine b ^ d)
    10 fun _ _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^26)).times
      ((axis_eq b).power _)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def sides (b k : ℕ) := if k < 10 then (integer 1).minus (axis b) else (integer 1).plus (axis b)
def sidePoly (b k : ℕ) := if k < 10 then 1 - affine b else 1 + affine b

theorem sides_eq (b k : ℕ) : Models pairLayout (sides b k) (sidePoly b k) :=
  by unfold sides sidePoly;split
     · exact Models.one.minus (axis_eq _)
     · exact Models.one.plus (axis_eq _)

def support (b w m : ℕ) : Entry :=
  (integer m).times (total (fun k => (sides b k).times ((band b w k).power 2)) 20)

def supportPoly (b w m : ℕ) : Poly :=
  m * ∑ k ∈ range 20, sidePoly b k * bandPoly b w k ^ 2

theorem support_eq (b w m : ℕ) : Models pairLayout (support b w m) (supportPoly b w m) :=
  (Models.integer m).times (Models.total (q := fun k => sidePoly b k * bandPoly b w k ^ 2)
    20 fun k _ => (sides_eq b k).times ((band_eq b w k).power 2))

theorem support_nonnegative {x : Vector3} (hx : Cube x) (b w m : ℕ) :
    0 ≤ eval x (supportPoly b w m) := by
  have ht := abs_le.mp (axis_range hx b)
  simp only [supportPoly,map_mul,map_sum,map_pow,map_natCast]
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _))
  unfold sidePoly
  split <;> simp only [map_add,map_sub,map_one] <;> linarith only [ht.1,ht.2]

end T22.Labelled.Seal.Solid
