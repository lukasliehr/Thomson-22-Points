import T22.RefStrongShift

noncomputable section
namespace T22.Labelled.Seal.Patch
open Moment.Theta T22.Labelled.Kronecker Entry MvPolynomial Real
open CAP.Wsos (tV)
open scoped RealInnerProductSpace

variable (a b c : Fin 3)

def packTerm (t : Term) : Entry :=
  (((rat t.num (2^30)).times (cheb (variableAt triLayout a) t.i)).times
    (cheb (variableAt triLayout b) t.j)).times (cheb (variableAt triLayout c) t.k)

def polyTerm (t : Term) : Poly :=
  C ((t.num : ℝ)/2^30) * tV (X a) t.i * tV (X b) t.j * tV (X c) t.k

theorem packTerm_eq (t : Term) : Models triLayout (packTerm a b c t) (polyTerm a b c t) :=
  ((((Models.rat t.num (2^30) (by norm_num)).times ((Models.variableAt a).cheb t.i)).times
    ((Models.variableAt b).cheb t.j)).times ((Models.variableAt c).cheb t.k)).congr
      (by simp only [polyTerm,Nat.cast_pow,Nat.cast_ofNat])

theorem evalTerm (t : Term) (x : Vector3) :
    eval x (polyTerm a b c t) = t.value (x a) (x b) (x c) :=
  by simp only [polyTerm,map_mul,eval_C,CAP.Wsos.map_tV,eval_X,Term.value,div_mul_eq_mul_div]

def packList : List Term → Entry
  | [] => integer 0
  | t::ts => (packTerm a b c t).plus (packList ts)

def polyList (l : List Term) := (l.map (polyTerm a b c)).sum

theorem packList_eq : ∀ l, Models triLayout (packList a b c l) (polyList a b c l)
  | [] => Models.zero
  | t::l => by simpa only [packList,polyList,List.map_cons,List.sum_cons] using
      (packTerm_eq a b c t).plus (packList_eq l)

theorem evalList (x : Vector3) : ∀ l, eval x (polyList a b c l) = value l (x a) (x b) (x c)
  | [] => by simp [value,polyList]
  | t::l => by simpa only [value,polyList,List.map_cons,List.sum_cons,map_add,evalTerm] using
      (congrArg (t.value (x a) (x b) (x c) + ·) (evalList x l))

def piNum (p : Bool) : ℤ := if p then 6283185307179588 else -6283185307179586

theorem pi_eq (p : Bool) {d : ℕ} (hd : 0 < d) :
    Models triLayout (rat (piNum p) (10^15*d)) (C (2 * cap p / d)) :=
  (Models.rat _ _ (by positivity : 0 < (10:ℕ)^15*d)).congr
    (by cases p <;> norm_num [piNum,cap,div_mul_eq_div_div])

def pack (d : ℕ) (t : Patch) : Entry :=
  (rat t.weight (2^64)).times ((packList a b c t.terms).minus (rat (piNum t.p) (10^15*d)))

def poly (d : ℕ) (t : Patch) : Poly :=
  C ((t.weight : ℝ)/2^64) * (polyList a b c t.terms - C (2*cap t.p/d))

theorem pack_eq {d : ℕ} (hd : 0 < d) (t : Patch) :
    Models triLayout (pack a b c d t) (poly a b c d t) :=
  ((Models.rat t.weight (2^64) (by norm_num)).times
    ((packList_eq a b c t.terms).minus (pi_eq t.p hd))).congr
      (by simp only [poly,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast])

def packAll (d : ℕ) : List Patch → Entry
  | [] => integer 0
  | t::l => (pack a b c d t).plus (packAll d l)

def polynomials (d : ℕ) (l : List Patch) := (l.map (poly a b c d)).sum

theorem packAll_eq {d : ℕ} (hd : 0 < d) :
    ∀ l, Models triLayout (packAll a b c d l) (polynomials a b c d l)
  | [] => Models.zero
  | t::l => by simpa only [packAll,polynomials,List.map_cons,List.sum_cons] using
      (pack_eq a b c hd t).plus (packAll_eq hd l)

end T22.Labelled.Seal.Patch
