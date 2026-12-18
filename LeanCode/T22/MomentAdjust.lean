import T22.MomentAdjustData

/-! Transfer of the exceptional row's four-point certificates to
the signed triangle calculation, in the latter's normalized variables. -/
noncomputable section
namespace T22.Moment.QuadCharge
open Labelled Labelled.Factory Labelled.Kronecker Labelled.Seal MvPolynomial
open scoped RealInnerProductSpace

def val3 (w : ℕ) (x y z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 35, ((signed 56 w n : ℝ)/2^42) *
    x^(exp n).1 * y^(exp n).2.1 * z^(exp n).2.2

def pack3 (w : ℕ) : Entry :=
  Entry.total (fun n =>
    (((Entry.rat (signed 56 w n) (2^42)).times
        ((Entry.variableAt triLayout 0).power (exp n).1)).times
        ((Entry.variableAt triLayout 1).power (exp n).2.1)).times
        ((Entry.variableAt triLayout 2).power (exp n).2.2)) 35

def poly3 (w : ℕ) : Poly :=
  ∑ n ∈ Finset.range 35, C ((signed 56 w n : ℝ)/2^42) *
    X (0:Fin 3)^(exp n).1 * X (1:Fin 3)^(exp n).2.1 * X (2:Fin 3)^(exp n).2.2

theorem pack3_eq (w : ℕ) : Models triLayout (pack3 w) (poly3 w) := by
  unfold pack3 poly3
  apply Models.total
  intro n _
  have h := Models.rat (P:=triLayout) (signed 56 w n) (2^42) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact ((h.times ((Models.variableAt 0).power _)).times
    ((Models.variableAt 1).power _)).times ((Models.variableAt 2).power _)

theorem eval3 (w : ℕ) (x : Vector3) :
    eval x (poly3 w) = val3 w (x 0) (x 1) (x 2) := by
  simp only [poly3,val3,map_sum,map_mul,map_pow,eval_C,eval_X]

def coord (Y : Config) (i j : Label) : ℝ :=
  (segment (Census.strong.row 2) i j).prod.coord ⟪Y i,Y j⟫

def Q (Y : Config) (i j k : Label) : ℝ :=
  if i < j ∧ j < k then val3 (adjust i j k) (coord Y i j) (coord Y i k) (coord Y j k)
  else 0

theorem coord_swap (Y : Config) (i j : Label) : coord Y i j = coord Y j i :=
  by rw [coord,coord,Seal.segment,Seal.segment,tag_swap,real_inner_comm]

end T22.Moment.QuadCharge
