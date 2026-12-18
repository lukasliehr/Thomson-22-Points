import T22.RefPayload
import T22.RefCheck

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial
open CAP.Wsos (Params tV)
open Entry Residual

def cheb (a : Entry) : ℕ → Entry
  | 0 => integer 1
  | 1 => a
  | n+2 => (((integer 2).times a).times (cheb a (n+1))).minus (cheb a n)

theorem Models.cheb {P : Params} {a : Entry} {p : Poly} (h : Models P a p) :
    ∀ n, Models P (Kronecker.cheb a n) (tV p n)
  | 0 => by simpa only [Kronecker.cheb,tV] using (one (P := P))
  | 1 => by simpa only [Kronecker.cheb,tV] using h
  | n+2 => by simpa only [Kronecker.cheb,tV] using
      (((two.times h).times (Models.cheb h (n+1))).minus (Models.cheb h n))

def chebTensor (P : Params) (k : Fin 3 → ℕ) : Entry :=
  ((cheb (variableAt P 0) (k 0)).times (cheb (variableAt P 1) (k 1))).times
    (cheb (variableAt P 2) (k 2))

theorem models_tensor (P : Params) (k : Fin 3 → ℕ) :
    Models P (chebTensor P k) (tensor k) :=
  ((((Models.variableAt 0).cheb (k 0)).times
    ((Models.variableAt 1).cheb (k 1))).times ((Models.variableAt 2).cheb (k 2)))

def signedTerm (r : Residual) (k : ℕ) : Entry :=
  let e := rat (CAP.slot r.width r.mags k) r.den
  if CAP.slot 1 r.signs k = 1 then e.neg else e

theorem signedTerm_eq (P : Params) {r : Residual} (hd : 0 < r.den) (k : ℕ) :
    Models P (signedTerm r k) (C (r.value k)) :=
  have h : Models P (rat (CAP.slot r.width r.mags k) r.den)
      (C ((CAP.slot r.width r.mags k : ℝ) / r.den)) :=
    (Models.rat _ _ hd).congr (by simp)
  if b : CAP.slot 1 r.signs k = 1 then by simpa only [signedTerm,b,if_true,value,map_neg] using h.neg
  else by simpa only [signedTerm,if_neg b,value] using h

def tail (P : Params) (r : Residual) {n : ℕ} [NeZero n] (p : Fin n → Fin 3 → ℕ) : Entry :=
  (rat ((r.pos : ℤ)-r.neg) r.den).plus
    (sumF fun i => (signedTerm r i.val).times (chebTensor P (p i)))

theorem models_tail (P : Params) {r : Residual} (hd : 0 < r.den)
    {n : ℕ} [NeZero n] (p : Fin n → Fin 3 → ℕ) :
    Models P (tail P r p) (r.rem p).poly :=
  ((Models.rat ((r.pos : ℤ)-r.neg) r.den hd).plus
    (Models.sumF fun i => (signedTerm_eq P hd i.val).times (models_tensor P (p i)))).congr
      (by simp only [Residual.rem,Remainder.poly,Int.cast_sub,Int.cast_natCast]; rfl)

theorem models_pair_tail (i j : Label) :
    Models pairs (tail pairs (pairRow i j) pPowers) ((pairRow i j).rem pPowers).poly :=
  have h : (pairRow i j).pairOK = true := pairs_checked _
  models_tail _ (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1) _

theorem models_triple_tail (i j k : Label) :
    Models triples (tail triples (tripleRow i j k) (tPowers i j k)) ((tripleRow i j k).rem (tPowers i j k)).poly :=
  have h : (tripleRow i j k).tripleOK = true := triples_checked _
  models_tail _ (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1) _

end T22.Labelled.Kronecker
