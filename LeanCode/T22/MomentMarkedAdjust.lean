import T22.RankMarkedSegment
import T22.MomentAdjustData

/-! Common triple corrections for the marked rows. Normalization is
always in the full interval, including the conditional weak terms. -/
noncomputable section
namespace T22.Moment.MarkCharge
open Labelled Labelled.Factory Labelled.Kronecker Labelled.Seal MvPolynomial
open scoped RealInnerProductSpace
open CAP.Wsos (Params)

structure Bank where
  rows : List ℕ
  words : List (List ℕ)

def adjust (b : Bank) (i j k : Label) :=
  pick b.words (CAP.slot 16 (b.rows.getD i.val 0) (4*(j.val*22+k.val)))

def weakAdjust (b : Bank) (i j k : Label) (p : Fin 3) :=
  pick b.words (CAP.slot 16 (b.rows.getD i.val 0) (4*(j.val*22+k.val)+1+p.val))

abbrev exp := QuadCharge.exp
abbrev Triple := Label × Label × Label
abbrev Ticket := Triple × Bool × ℕ

def val3 (w : ℕ) (x y z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 35, ((signed 64 w n : ℝ)/2^48) *
    x^(exp n).1 * y^(exp n).2.1 * z^(exp n).2.2

def pack3 (P : Params) (w : ℕ) : Entry :=
  Entry.total (fun n =>
    (((Entry.rat (signed 64 w n) (2^48)).times
        ((Entry.variableAt P 0).power (exp n).1)).times
        ((Entry.variableAt P 1).power (exp n).2.1)).times
        ((Entry.variableAt P 2).power (exp n).2.2)) 35

def poly3 (w : ℕ) : Poly :=
  ∑ n ∈ Finset.range 35, C ((signed 64 w n : ℝ)/2^48) *
    X (0:Fin 3)^(exp n).1 * X (1:Fin 3)^(exp n).2.1 * X (2:Fin 3)^(exp n).2.2

theorem pack3_eq (P : Params) (w : ℕ) : Models P (pack3 P w) (poly3 w) := by
  unfold pack3 poly3
  apply Models.total
  intro n _
  have h := Models.rat (P:=P) (signed 64 w n) (2^48) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact ((h.times ((Models.variableAt 0).power _)).times
    ((Models.variableAt 1).power _)).times ((Models.variableAt 2).power _)

theorem eval3 (w : ℕ) (x : Vector3) :
    eval x (poly3 w) = val3 w (x 0) (x 1) (x 2) := by
  simp only [poly3,val3,map_sum,map_mul,map_pow,eval_C,eval_X]

def coord (w : ℕ) (Y : Config) (i j : Label) : ℝ :=
  (Labelled.Seal.Marked.segment w i j).coord ⟪Y i,Y j⟫

theorem coord_swap (w : ℕ) (Y : Config) (i j : Label) : coord w Y i j = coord w Y j i :=
  by rw [coord,coord,Labelled.Seal.Marked.segment_swap,real_inner_comm]

def readTicket (w : ℕ) (Y : Config) (t : Ticket) : ℝ :=
  if t.2.1 = true ∧ 0.475 ≤ ⟪Y t.1.1,Y t.1.2.1⟫ then 0
  else val3 t.2.2 (coord w Y t.1.1 t.1.2.1) (coord w Y t.1.1 t.1.2.2)
    (coord w Y t.1.2.1 t.1.2.2)

def active (Y : Config) (i j k : Label) : Fin 3 → Prop :=
  ![⟪Y i,Y j⟫ < 0.475,⟪Y i,Y k⟫ < 0.475,⟪Y j,Y k⟫ < 0.475]

open scoped Classical in
def Q (b : Bank) (w : ℕ) (Y : Config) (i j k : Label) : ℝ :=
  let f := fun t => val3 t (coord w Y i j) (coord w Y i k) (coord w Y j k)
  if i < j ∧ j < k then f (adjust b i j k) +
    ∑ p, if active Y i j k p then f (weakAdjust b i j k p) else 0
  else 0

end T22.Moment.MarkCharge
