import T22.RefPayloadData
import T22.RefRounded

/-! The complete degree-ten certificate. Nonzero orders of the angular
forms have degree at most five minus their order. The 86 square-factor
templates are transported through explicit permutations of the three axes.
The Chebyshev residuals themselves use a separate, finer quotient. -/

noncomputable section
namespace T22.Labelled.Factory
open MvPolynomial

def pick (b : List (List ℕ)) (n : ℕ) : ℕ := (b.getD (n / 16) []).getD (n % 16) 0

def lookup (b : List ℕ) (i j : Label) (k : ℕ) : ℕ :=
  CAP.slot 16 (b.getD i.val 0) (j.val * 22 + k)

def signed (w x a : ℕ) : ℤ :=
  let v := CAP.slot w x a
  let z : ℤ := (Nat.land (2^(w-1)-1) v : ℕ)
  if v < 2^(w-1) then z else -z

def normCoord (s : Span) : Uni :=
  Polynomial.C ((s.hi - s.lo)⁻¹) *
    (2 * Polynomial.X - Polynomial.C s.lo - Polynomial.C s.hi)

def yWord (i : Label) (k : Fin 6) (j : Label) : ℕ :=
  pick features (lookup featureLink i j k.val)

def y (i : Label) (k : Fin 6) (j : Label) (a : Fin 106) (d : ℕ) : ℤ :=
  signed 48 (yWord i k j) (6*a.val + d)

def rootFeatures : Feature := fun i k j a =>
  let u := normCoord (Reference.segment i j).prod
  ∑ d ∈ Finset.range (6-k.val), Polynomial.C ((y i k j a d : ℝ)/2^34) * u^d

def shareWord (i j k : Label) := pick shares (lookup shareLink i j k.val)

def sharePoly : Share := fun i j k =>
  let u := normCoord (Reference.segment i j).prod
  ∑ d ∈ Finset.range 11, Polynomial.C ((signed 56 (shareWord i j k) d : ℝ)/2^42) * u^d

def minorWord (i j : Label) : ℕ := pick minors (CAP.slot 8 minorLink (22*i.val+j.val))

def pairSquares (i j : Label) : Squares where
  n := 22
  weight a := if a.val < 11 then .lo 0 else .hi 0
  column a := ∑ d ∈ Finset.range 11,
    C ((signed 48 (minorWord i j) (11*a.val + d) : ℝ)/2^34) * X 0 ^ d

def axis (code n : ℕ) : Fin 3 := Fin.ofNat 3 (CAP.slot 2 permCode (3 * (code % 8) + n))

def weight (code b : ℕ) : Weight :=
  if b = 0 then .one else if b = 7 then .det
  else if b % 2 = 1 then .lo (axis code ((b-1)/2)) else .hi (axis code ((b-1)/2))

def block (a : ℕ) : ℕ := if a < 55 then 0 else 1 + (a-55) / 35

def offset (a : ℕ) : ℕ := if a < 55 then a else (a-55) % 35

def length (b : ℕ) : ℕ := if b = 0 then 56 else if b = 7 then 20 else 35

def monoExp (n d : ℕ) : ℕ :=
  let r := if n = 0 then Residual.degree0 else if n = 1 then Residual.degree1 else Residual.degree2
  if d = 0 then 0 else CAP.slot 4 r (d-1)

def monoTerm (code d : ℕ) : Poly :=
  X (axis code 0) ^ monoExp 0 d * X (axis code 1) ^ monoExp 1 d * X (axis code 2) ^ monoExp 2 d

def squareWord (code b : ℕ) := pick squareBlocks (8 * (code / 8) + b)

def squareColumn (code a : ℕ) : Poly :=
  let b := block a
  let n := length b
  ∑ d ∈ Finset.range n, C ((signed 48 (squareWord code b) (n * offset a + d) : ℝ)/2^34) *
    monoTerm code d

def tripleSquares (i j k : Label) : Squares where
  n := 285
  weight a := weight (lookup squareLink i j k.val) (block a.val)
  column a := squareColumn (lookup squareLink i j k.val) a.val

def candidate : Payload := ⟨rootFeatures,sharePoly,pairSquares,tripleSquares⟩

theorem checked_rounding : refLedger.Rounding (sheet (forms candidate)) := rounded candidate

theorem candidate_realized (h : Identities candidate) : Realized := realized h

end T22.Labelled.Factory

namespace T22.Reference
open Labelled.Factory

theorem comparison_of_identities {s : ℝ} {Y : Config} (h : Identities candidate)
    (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (ha : admissible Y) (hy : Domain Y) :
    Local.Comparison (P s) Y :=
  comparison (candidate_realized h) hs ha hy

end T22.Reference
