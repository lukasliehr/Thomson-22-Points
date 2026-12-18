import T22.RefRouting
import T22.RefFactors

/-! The dyadic factors, all signed Chebyshev residuals and all rounded
costs are fixed. The remaining checks are equalities in the polynomial
ring, independent of the configuration and the candidate parameter. -/
noncomputable section
namespace T22.Labelled.Factory
open Residual CAP.ThreePoint

structure Squares where
  n : ℕ
  weight : Fin n → Weight
  column : Fin n → Poly

def Squares.finish (s : Squares) (r : Remainder) : Witness :=
  ⟨s.n,s.weight,s.column,r⟩

structure Payload where
  f : Feature
  p : Share
  pairs : Label → Label → Squares
  triples : Label → Label → Label → Squares

def forms (x : Payload) : Forms where
  data := data x.f x.p
  pair i j := (x.pairs i j).finish ((pairRow i j).rem pPowers)
  triple i j k := (x.triples i j k).finish ((tripleRow i j k).rem (tPowers i j k))

theorem triple_rounded (x : Payload) (i j k : Label) (h : Distinct3 i j k) :
    refLedger.rawTriple i j k ≤ 10^30 * (sheet (forms x)).c i j k :=
  have e := triples_match i j k h.1 h.2.1 h.2.2
  have h₁ : (tripleRow i j k).tripleOK = true := triples_checked _
  have h₂ := triple_floor h₁ (tPowers i j k)
  (congrArg (fun n : ℕ => (n : ℝ) - 2^127) e.symm).trans_le h₂

theorem pair_rounded (x : Payload) (i j : Label) (h : i ≠ j) :
    10^30 * (sheet (forms x)).ε i j ≤ refLedger.rawLoss i j :=
  have e := pairs_match i j h
  have h₁ : (pairRow i j).pairOK = true := pairs_checked _
  have h₂ := pair_floor h₁ pPowers (Reference.segment i j).dist.positive
    ((congrArg (fun n : ℕ => (n : ℝ) / 2^60) e.2).trans (lo_eq i j))
  h₂.trans_eq (congrArg (fun n : ℕ => (n : ℝ)) e.1)

theorem rounded (x : Payload) : refLedger.Rounding (sheet (forms x)) :=
  ⟨triple_rounded x, pair_rounded x,root_cost x.f x.p,label_cost x.f x.p⟩

structure Identities (x : Payload) : Prop where
  pair : ∀ i j, i ≠ j → (sheet (forms x)).PairCheck (penaltyExtra Reference.center) i j
  triple : ∀ i j k, Distinct3 i j k → (sheet (forms x)).TripleCheck i j k

theorem realized {x : Payload} (h : Identities x) : Realized :=
  ⟨forms x,h.pair,h.triple,rounded x⟩

end T22.Labelled.Factory
