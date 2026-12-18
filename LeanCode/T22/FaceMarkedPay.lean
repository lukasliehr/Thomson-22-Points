import T22.FaceMarkedCount
import T22.FaceMarkedRound
import T22.MomentGateCharge

/-! The total charge on a pair includes the condition, its two
vertex costs and the four conditional face contributions. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

open Rank.Labels Moment.Marked Endgame
namespace Piece

def principal (n : ℕ) : Entry :=
  total (fun d => (rat (signed 96 n d) (2^48)).times ((variableAt pairLayout 0).power d)) 5

def principalPoly (n : ℕ) : Poly :=
  ∑ d ∈ range 5, C ((signed 96 n d : ℝ)/2^48) * X 0 ^ d

theorem principal_eq (n : ℕ) : Models pairLayout (principal n) (principalPoly n) :=
  Models.total (q := fun d => C ((signed 96 n d : ℝ)/2^48) * X 0 ^ d)
    5 fun _ _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^48)).times
      ((Models.variableAt 0).power _)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

theorem principal_eval (x : Vector3) (n : ℕ) :
    eval x (principalPoly n) = Transfer.value n (x 0) :=
  by simp only [principalPoly,Transfer.value,map_sum,map_mul,map_pow,eval_C,eval_X]

structure Job where
  g : Marked
  gates : Gates
  T : Transfer
  rates : Rates
  mesh : Mesh
  rule : Condition
  charts : Bool

namespace Job
variable (a : Job)

def term (i j : Label) (k : ℕ) : Entry :=
  if edge a.g.q i j then
    if k = 3 then ((integer 2).times (principal (a.T.inserted i j))).plus
      (rat (a.rates.price a.mesh a.rule i j) (2^96))
    else (integer k).times (principal (a.T.lost i j))
  else integer 0

def termPoly (i j : Label) (k : ℕ) : Poly :=
  if edge a.g.q i j then
    if k = 3 then 2 * principalPoly (a.T.inserted i j) +
      C ((a.rates.price a.mesh a.rule i j:ℝ)/2^96)
    else k * principalPoly (a.T.lost i j)
  else 0

theorem term_eq (i j : Label) (k : ℕ) : Models pairLayout (a.term i j k) (a.termPoly i j k) := by
  unfold term termPoly
  split_ifs
  · exact (Models.two.times (principal_eq _)).plus
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^96)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat]))
  · exact (Models.integer k).times (principal_eq _)
  · exact Models.zero

theorem term_value {Y : Config} (s : Setup Y a.g.q a.g.word)
    {i j : Label} (h : i < j) :
    eval (coords a.g.word Y i j) (a.termPoly i j (mode Y a.g.q i j)) =
      a.T.price a.g.word Y a.g.q i j + a.rates.fee a.mesh a.rule Y a.g.q i j := by
  unfold termPoly Transfer.price Rates.fee
  split
  · rename_i e
    simp only [weak s.s h e]
    unfold Transfer.atEdge
    by_cases hu : j ∈ Price.actual Y a.g.q i
    · have t := (Price.inserted.mp hu).2
      simp only [hu,t,decide_true,if_true,map_add,map_mul,map_ofNat,eval_C,principal_eval]
      rfl
    · have t : ¬⟪Y i,Y j⟫ < 0.475 := fun z => hu (Price.inserted.mpr ⟨e,z⟩)
      simp only [if_neg hu,mode,decide_eq_false t,Bool.false_eq_true,if_false,map_mul,
         map_natCast,principal_eval,add_zero]
      rfl
  · rename_i ne
    have no : j ∉ Price.actual Y a.g.q i := fun z => ne (Price.inserted.mp z).1
    simp [no]

def variableFor (i j : Label) := a.charts && edge a.g.q i j
def core (i j : Label) : Entry :=
  let t := tag a.g.word i j
  (Minor.quoteAt pairLayout t).minus
    (a.g.kAt i j (point a.g.word i j) (variableAt pairLayout 0))

def corePoly (i j : Label) :=
  Minor.poly (tag a.g.word i j) - a.g.forms.pairPoly Zero i j ((segment a.g.word i j).affine 0)

theorem core_eq (ok : validStore a.g.rows = true) {i j : Label} (h : i < j) :
    Models pairLayout (a.core i j) (a.corePoly i j) :=
  (Minor.quote_eq _ _).minus (a.g.kAt_eq ok (point_eq _ _ _) (a.g.at_axis _ h.ne 0))

end Job
end Piece
end T22.Labelled.Seal.Marked
