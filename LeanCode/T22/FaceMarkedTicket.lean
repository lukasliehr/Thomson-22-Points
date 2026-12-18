import T22.FaceMarkedPay

/-! Packed witnesses for one qx instance. Repeated square factors are
shared across the unlabelled orbits. Different labels can still use
different residual polynomials. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

open Rank.Labels Moment.Marked Endgame
namespace Piece

structure Book where
  rates : Rates
  amounts : ℕ
  ratesIndex : List ℕ
  factorIndex : List ℕ
  factors : List (List Factors)
  tails : List (List ℕ)

namespace Book
variable (b : Book) (a : Job)

def units (i j : Label) : ℤ := signed 128 b.amounts (22*i.val+j.val)
def fee (i j : Label) := (b.units i j:ℝ) / 10^30

def key (r : List ℕ) (i j : Label) (k : ℕ) :=
  CAP.slot 16 (r.getD i.val 0) (4*j.val + min k 3)

def factorsAt (i j : Label) (k : ℕ) :=
  let n := key b.factorIndex i j k
  ((b.factors.getD (n/16) []).getD (n%16) ⟨0,0,0,0⟩)

def tailAt (i j : Label) (k : ℕ) := pick b.tails (key b.ratesIndex i j k)

def bill (i j : Label) (k : ℕ) : Entry :=
  let y := arg (a.variableFor i j) a.g.word i j k
  ((((a.core i j).minus (a.gates.pack i j k)).minus (a.term i j k)).minus
    ((b.factorsAt i j k).calcAt y)).minus (rat (b.units i j) (10^30))

def check (i j : Label) (k : ℕ) :=
  precise (b.bill a i j k) (arg (a.variableFor i j) a.g.word i j k) (b.tailAt i j k)

theorem bill_eq (ok : validStore a.g.rows = true) {i j : Label} (h : i < j) (k : ℕ) :
    let y := expr (a.variableFor i j) a.g.word i j k
    Models pairLayout (b.bill a i j k)
      (a.corePoly i j - a.gates.fee i j k - a.termPoly i j k -
        (b.factorsAt i j k).polyAt y - C (b.fee i j)) :=
  ((((a.core_eq ok h).minus (a.gates.gate_eq i j k)).minus (a.term_eq i j k)).minus
    ((b.factorsAt i j k).eq (arg_eq _ _ _ _ _))).minus
      ((Models.rat _ _ (by norm_num : 0 < (10:ℕ)^30)).congr
        (by simp only [fee,Nat.cast_pow,Nat.cast_ofNat]))

def gate (Y : Config) (i j : Label) :=
  eval (coords a.g.word Y i j) (a.gates.fee i j (mode Y a.g.q i j))

def Valid (Y : Config) (i j : Label) :=
  K (a.g.forms.roots Y) (a.g.forms.shares Y) (a.g.forms.zonal Y) (extras Zero Y) i j +
    gate a Y i j + a.T.price a.g.word Y a.g.q i j + a.rates.fee a.mesh a.rule Y a.g.q i j +
    b.fee i j ≤ 2*‖Y i - Y j‖⁻¹

theorem valid (ok : validStore a.g.rows = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word)
    {i j : Label} (h : i < j) (hp : b.check a i j (mode Y a.g.q i j) = true) :
    b.Valid a Y i j := by
  have hc := cube s h
  have hz := bounded s h (a.variableFor i j) (fun e => (Bool.and_eq_true_iff.mp e).2)
  have ht := precise_lower (b.bill_eq a ok h _) (arg_eq _ _ _ _ _) hp hc hz
  have hn := (b.factorsAt i j (mode Y a.g.q i j)).nonneg hz
  have ha := s.s.minimal.1
  have hd : 0 < ‖Y i - Y j‖ := norm_sub_pos_iff.mpr (ha.1.ne h.ne)
  have upper := Minor.quote_bound a.g.word i j hc hd
    (by rw [point_value];exact chord_sq ha i j)
  have he := point_value a.g.word Y i j
  simp only [Job.corePoly,map_sub,eval_C,a.g.forms.eval_pairPoly Zero ha _ i j he,
    a.term_value s h] at ht
  unfold Valid gate
  linarith only [ht,hn,upper]

end Book
end Piece
end T22.Labelled.Seal.Marked
