import T22.RefSquares

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial Factory Entry
open CAP.Wsos (Params)

def band (i j : Label) := Reference.bands (min i j) (max i j)

theorem band_swap (i j : Label) : band i j = band j i := by simp [band,min_comm,max_comm]

def lo : Reference.Band → ℤ
  | .contact => 47500000
  | .sparse => -100000000
  | .single _ => -54875000
  | .double _ _ => -49721449

def hi : Reference.Band → ℤ
  | .contact => 79500000
  | .sparse => 11500000
  | _ => 47500000

def diff : Reference.Band → ℕ
  | .contact => 32000000
  | .sparse => 111500000
  | .single _ => 102375000
  | .double _ _ => 97221449

def cLo : Reference.Band → ℕ
  | .contact => 738229963000564958
  | .sparse => 1533862299080103570
  | _ => 1181392989472242325

def cHi : Reference.Band → ℕ
  | .contact => 1181392989472242326
  | .sparse => 2305843009213693952
  | .single _ => 2029109094391865594
  | .double _ _ => 1995063615929494600

theorem band_eq (b : Reference.Band) :
    ((lo b : ℝ) + hi b) / (2 * 10^8) = (b.segment.prod.lo+b.segment.prod.hi)/2 ∧
    (diff b : ℝ) / (2 * 10^8) = (b.segment.prod.hi-b.segment.prod.lo)/2 ∧
    0 < diff b ∧
    (10:ℝ)^8 / diff b = (b.segment.prod.hi-b.segment.prod.lo)⁻¹ ∧
    (lo b : ℝ) / 10^8 = b.segment.prod.lo ∧ (hi b : ℝ) / 10^8 = b.segment.prod.hi ∧
    ((cLo b : ℝ) + cHi b) / 2^61 = (b.segment.dist.lo+b.segment.dist.hi)/2 ∧
    ((cHi b : ℝ) - cLo b) / 2^61 = (b.segment.dist.hi-b.segment.dist.lo)/2 := by
  cases b <;> dsimp [Reference.Band.segment,Reference.contactSeg,Reference.sparseSeg,Reference.singleSeg,Reference.doubleSeg] <;> norm_num [lo,hi,diff,cLo,cHi]

def product (b : Reference.Band) (x : Fin 3) : Entry :=
  (rat (lo b + hi b) (2*10^8)).plus ((rat (diff b) (2*10^8)).times (variableAt triples x))

def chord (b : Reference.Band) : Entry :=
  (rat ((cLo b : ℤ)+cHi b) (2^61)).plus
    ((rat ((cHi b : ℤ)-cLo b) (2^61)).times (variableAt pairs 0))

theorem product_eq (b : Reference.Band) (x : Fin 3) :
    Models triples (product b x) (b.segment.prod.affine x) :=
  let ⟨e,f,_⟩ := band_eq b
  ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)*10^8)).plus
    ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)*10^8)).times (Models.variableAt x))).congr
      (by simp only [Span.affine,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,e,f])

theorem chord_eq (b : Reference.Band) :
    Models pairs (chord b) (b.segment.dist.toSpan.affine 0) :=
  let ⟨_,_,_,_,_,_,e,f⟩ := band_eq b
  ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^61)).plus
    ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^61)).times (Models.variableAt 0))).congr
      (by simp only [Span.affine,Int.cast_add,Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,e,f])

def normalized (b : Reference.Band) (t : Entry) : Entry :=
  (rat (10^8) (diff b)).times ((((integer 2).times t).minus (rat (lo b) (10^8))).minus
    (rat (hi b) (10^8)))

theorem normalized_eq (b : Reference.Band) {t : Entry} {u : Poly} (h : Models pairs t u) :
    Models pairs (normalized b t) (plug (normCoord b.segment.prod) u) :=
  let ⟨_,_,h₁,h₂,h₃,h₄,_⟩ := band_eq b
  ((Models.rat ((10:ℤ)^8) _ h₁).times
    ((((Models.two.times h).minus (Models.rat _ _ (by norm_num : 0 < (10:ℕ)^8)))).minus
      (Models.rat _ _ (by norm_num : 0 < (10:ℕ)^8)))).congr
      (by simp only [plug,normCoord,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_sub,
        Polynomial.eval₂_X,Polynomial.eval₂_ofNat,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,h₂,h₃,h₄])

theorem norm_affine (s : Span) (x : Fin 3) :
    plug (normCoord s) (s.affine x) = X x :=
  have h : s.hi - s.lo ≠ 0 := (sub_pos.mpr s.ordered).ne'
  have twice (t : ℝ) : (2:Poly) * C (t/2) = C t := by rw [← map_ofNat C 2, ← C_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hh : (2:Poly) * s.affine x - C s.lo - C s.hi = C (s.hi-s.lo) * X x :=
    by rw [Span.affine,mul_add,← mul_assoc,twice,twice,map_add]; ring
  by simp only [plug,normCoord,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_sub,
      Polynomial.eval₂_X,Polynomial.eval₂_ofNat,hh,← mul_assoc,← C_mul,inv_mul_cancel₀ h,map_one,one_mul]

end T22.Labelled.Kronecker
