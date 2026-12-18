import T22.FaceMarkedScan
import T22.RankMarkedCheck
import T22.RefStrongExpenses

/-! Exact signed ledger for the marked tests. Only increasing
triples enter the sum. The second scale is common to all
indicator, valence and four-label contributions. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Piece
open Rank.Labels Finset T22.Labelled.Kronecker Entry

def sumI (f : Label → ℤ) : ℤ := Digits.total (fun i => f (vertex i)) 22

theorem sumI_cast (f : Label → ℤ) : (sumI f : ℝ) = ∑ i, (f i:ℝ) := by
  have e (v : Label) : vertex v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  rw [sumI,Digits.total_eq,← Fin.sum_univ_eq_sum_range]
  simp only [e,Int.cast_sum]

def tripleFunds (g : Marked) : ℤ :=
  sumI fun i => sumI fun j => if i < j then sumI fun k => if j < k then
    (g.led.net i.val j.val k.val:ℤ) - 2^127 else 0 else 0

def pairFunds (b : Book) : ℤ :=
  sumI fun i => sumI fun j => if i < j then b.units i j else 0

theorem tripleFunds_eq (g : Marked) :
    (tripleFunds g : ℝ) / 10^30 = Rank.TripleSum.triples g.credit := by
  have move (i j : Label) (f : Label → ℝ) :
      (if i < j then ∑ k, if j < k then f k else 0 else 0) =
      ∑ k, if i < j ∧ j < k then f k else 0 := by
    by_cases h : i < j <;> simp [h]
  simp only [tripleFunds,sumI_cast,Int.cast_ite,Int.cast_zero,Int.cast_sub,Int.cast_natCast,
    Int.cast_pow,Int.cast_ofNat,move,Rank.TripleSum.triples,Marked.credit,Ledger.rawTriple,
    sum_div,ite_div,zero_div]

theorem pairFunds_eq (b : Book) : (pairFunds b:ℝ) / 10^30 = Rank.pairs b.fee :=
  by simp only [pairFunds,sumI_cast,Int.cast_ite,Int.cast_zero,sum_div,ite_div,zero_div,Rank.pairs,Book.fee]

def costs (g : Marked) (i : Label) : Bool :=
  Case.expense (g.rooted i i i (integer 1) (integer 1) (integer 1) (integer 0) (integer 0))
    (Labelled.slot g.led.roots i.val) &&
  Case.expense (g.zonal i i (integer 1)) (Labelled.slot g.led.traces i.val)

theorem cost_bounds (g : Marked) (ok : validStore g.rows = true) {Y : Config} (ha : admissible Y)
    (i : Label) (h : costs g i = true) :
    10^30 * g.forms.roots Y i i i ≤ g.led.rawRoot i ∧
    10^30 * g.forms.zonal Y i i ≤ g.led.rawZ i :=
  let ⟨hr,hz⟩ := Bool.and_eq_true_iff.mp h
  have er := Case.expense_bound (g.rooted_eq ok Models.one Models.one Models.one
    (g.at_root i) (g.at_root i)) hr
  have ez := Case.expense_bound (g.zonal_eq ok i i Models.one) hz
  ⟨by simpa only [← g.forms.eval_rootCost ha,Data.rootCost,Ledger.rawRoot] using er,
   by simpa only [g.forms.eval_zonalPoly Y 0 i i (Data.eval_one ha 0 i),Ledger.rawZ] using ez⟩

def enough (b : Book) (a : Job) (units : ℕ) :=
  (3705750723 * 10^23 + (a.g.led.fixed:ℤ)) * 2^96 + 10^30 * units * 2^44 <
    (pairFunds b + tripleFunds a.g) * 2^96 + 10^30 * a.rates.base a.g.q a.rule

theorem enough_real (b : Book) (a : Job) (n : ℕ) (h : enough b a n)
    (ok : validStore a.g.rows = true) (hc : ∀ i, costs a.g i = true)
    {Y : Config} (ha : admissible Y) :
    2*185.28753615 + n/(2:ℝ)^52 <
      Rank.pairs b.fee + Rank.TripleSum.triples a.g.credit +
      (a.rates.base a.g.q a.rule:ℝ)/2^96 -
      Rank.TripleSum.rootConst (a.g.forms.roots Y) - trace (a.g.forms.zonal Y) := by
  have e : (3705750723 * 10^23 + (a.g.led.fixed:ℝ)) * 2^96 + 10^30 * n * 2^44 <
      (pairFunds b + (tripleFunds a.g:ℝ)) * 2^96 + 10^30 * (a.rates.base a.g.q a.rule:ℝ) :=
    by unfold enough at h;exact_mod_cast h
  rw [Ledger.fixed_cast] at e
  have r : 10^30 * Rank.TripleSum.rootConst (a.g.forms.roots Y) ≤ ∑ i, a.g.led.rawRoot i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => (cost_bounds a.g ok ha i (hc i)).1)
  have z : 10^30 * trace (a.g.forms.zonal Y) ≤ ∑ i, a.g.led.rawZ i :=
    (mul_sum _ _ _).trans_le (sum_le_sum fun i _ => (cost_bounds a.g ok ha i (hc i)).2)
  rw [← pairFunds_eq,← tripleFunds_eq]
  linarith only [r,z,e]

end T22.Labelled.Seal.Marked.Piece
