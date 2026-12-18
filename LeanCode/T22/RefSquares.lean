import T22.RefTail

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial Factory Entry
open CAP.Wsos (Params)

def wt (P : Params) (d : Entry) : Weight → Entry
  | .one => integer 1
  | .lo a => (integer 1).plus (variableAt P a)
  | .hi a => (integer 1).minus (variableAt P a)
  | .det => d

theorem Models.wt {P : Params} {d : Entry} {D : Poly} (h : Models P d D) :
    ∀ w, Models P (Kronecker.wt P d w) (Weight.poly D w)
  | .one => one
  | .lo a => one.plus (variableAt a)
  | .hi a => one.minus (variableAt a)
  | .det => h

def minorColumn (i j a : Label) : Entry :=
  total (fun d => (rat (signed 48 (minorWord i j) (11*a.val+d)) (2^34)).times
    ((variableAt pairs 0).power d)) 11

theorem minor_correct (i j a : Label) :
    Models pairs (minorColumn i j a) ((pairSquares i j).column a) :=
  Models.total (q := fun d => C ((signed 48 (minorWord i j) (11*a.val+d) : ℝ)/2^34) * X 0^d)
    11 fun d _ =>
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^34)).times
        ((Models.variableAt 0).power d)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def minorSum (i j : Label) : Entry :=
  sumF fun a : Label =>
    (wt pairs (integer 0) ((pairSquares i j).weight a)).times ((minorColumn i j a).power 2)

def pairRight (i j : Label) : Entry :=
  (Kronecker.tail pairs (Residual.pairRow i j) Residual.pPowers).plus (minorSum i j)

theorem pairRight_correct (i j : Label) :
    Models pairs (pairRight i j) (((forms candidate).pair i j).expand 0) :=
  (models_pair_tail i j).plus (Models.sumF fun a : Label =>
    (Models.zero.wt ((pairSquares i j).weight a)).times ((minor_correct i j a).power 2))

def mono (code d : ℕ) : Entry :=
  (((variableAt triples (axis code 0)).power (monoExp 0 d)).times
    ((variableAt triples (axis code 1)).power (monoExp 1 d))).times
    ((variableAt triples (axis code 2)).power (monoExp 2 d))

theorem mono_correct (code d : ℕ) : Models triples (mono code d) (monoTerm code d) :=
  ((((Models.variableAt _).power _).times ((Models.variableAt _).power _)).times
    ((Models.variableAt _).power _))

def col (code a : ℕ) : Entry :=
  let b := block a
  let n := Factory.length b
  total (fun d => (rat (signed 48 (squareWord code b) (n*offset a + d)) (2^34)).times
    (mono code d)) n

theorem col_correct (code a : ℕ) : Models triples (col code a) (squareColumn code a) :=
  let b := block a
  let n := Factory.length b
  Models.total (q := fun d => C ((signed 48 (squareWord code b) (n*offset a+d) : ℝ)/2^34) * monoTerm code d)
    n fun d _ =>
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^34)).times (mono_correct code d)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat]; rfl)

def weightedSum (code : ℕ) (d : Entry) : Entry :=
  sumF fun a : Fin 285 =>
    (wt triples d (weight code (block a.val))).times ((col code a.val).power 2)

def tripleRight (i j k : Label) (d : Entry) : Entry :=
  (Kronecker.tail triples (Residual.tripleRow i j k) (Residual.tPowers i j k)).plus
    (weightedSum (lookup squareLink i j k.val) d)

theorem tripleRight_correct (i j k : Label) {d : Entry} {D : Poly} (h : Models triples d D) :
    Models triples (tripleRight i j k d) (((forms candidate).triple i j k).expand D) :=
  let code := lookup squareLink i j k.val
  (models_triple_tail i j k).plus (Models.sumF fun a : Fin 285 =>
    (h.wt (weight code (block a.val))).times ((col_correct code a.val).power 2))

end T22.Labelled.Kronecker
