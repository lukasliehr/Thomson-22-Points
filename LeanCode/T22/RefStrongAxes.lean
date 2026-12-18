import T22.RefStrongBase

noncomputable section
namespace T22.Labelled.Seal
open T22.Labelled.Kronecker Entry MvPolynomial Factory
open CAP.Wsos (Params)

def low : ℕ → ℤ
  | 0 => 95
  | 1 => -200
  | 2 => -439
  | 3 => -17850
  | _ => -24725
def high : ℕ → ℤ
  | 0 => 159
  | 1 => 23
  | 2 => 348
  | 3 => 16873
  | _ => 24346
def den : ℕ → ℕ
  | 0 => 200
  | 1 => 200
  | 2 => 800
  | 3 => 35900
  | _ => 51800
def dist : ℕ → ℕ
  | 0 => 64
  | 1 => 223
  | 2 => 787
  | 3 => 34723
  | _ => 49071

def first : ℕ → ℕ
  | 0 => 738229963000564958
  | 1 => 1533862299080103570
  | 2 => 1225572370460820618
  | _ => 1187005339302233646
def last : ℕ → ℕ
  | 0 => 1181392989472242326
  | 1 => 2305843009213693952
  | 2 => 2029109094391865594
  | 3 => 1995063612384776929
  | _ => 1981762138318864393

def facts (l h : ℤ) (m d a z : ℕ) (u v r t : ℝ) : Prop :=
    ((l : ℝ) + h) / (2 * m) = (u+v)/2 ∧
    (d : ℝ) / (2 * m) = (v-u)/2 ∧
    0 < d ∧ 0 < m ∧
    (m:ℝ) / d = (v-u)⁻¹ ∧
    (l : ℝ) / m = u ∧ (h : ℝ) / m = v ∧
    ((a : ℝ) + z) / 2^61 = (r+t)/2 ∧
    ((z : ℝ) - a) / 2^61 = (t-r)/2 ∧
    (a : ℝ) / 2^60 = r

set_option maxHeartbeats 1200000 in
theorem segment_eq (b : ℕ) :
    ((low b : ℝ) + high b) / (2 * den b) = ((seg b).prod.lo+(seg b).prod.hi)/2 ∧
    (dist b : ℝ) / (2 * den b) = ((seg b).prod.hi-(seg b).prod.lo)/2 ∧
    0 < dist b ∧ 0 < den b ∧
    (den b:ℝ) / dist b = ((seg b).prod.hi-(seg b).prod.lo)⁻¹ ∧
    (low b : ℝ) / den b = (seg b).prod.lo ∧ (high b : ℝ) / den b = (seg b).prod.hi ∧
    ((first b : ℝ) + last b) / 2^61 = ((seg b).dist.lo+(seg b).dist.hi)/2 ∧
    ((last b : ℝ) - first b) / 2^61 = ((seg b).dist.hi-(seg b).dist.lo)/2 ∧
    (first b : ℝ) / 2^60 = (seg b).dist.lo :=
  match b with
  | 0 => (show facts (95) 159 200 64 738229963000564958 1181392989472242326 (19/40) (159/200)
      (738229963000564958/2^60) (1181392989472242326/2^60) from by norm_num [facts])
  | 1 => (show facts (-200) 23 200 223 1533862299080103570 2305843009213693952 (-1) (23/200)
      (1533862299080103570/2^60) (2305843009213693952/2^60) from by norm_num [facts])
  | 2 => (show facts (-439) 348 800 787 1225572370460820618 2029109094391865594 (-439/800) (87/200)
      (1225572370460820618/2^60) (2029109094391865594/2^60) from by norm_num [facts])
  | 3 => (show facts (-17850) 16873 35900 34723 1187005339302233646 1995063612384776929 (-357/718) (47/100)
      (1187005339302233646/2^60) (1995063612384776929/2^60) from by norm_num [facts])
  | _+4 => (show facts (-24725) 24346 51800 49071 1187005339302233646 1981762138318864393 (-989/2072) (47/100)
      (1187005339302233646/2^60) (1981762138318864393/2^60) from by norm_num [facts])

def product (b : ℕ) (x : Fin 3) : Entry :=
  (rat (low b + high b) (2*den b)).plus ((rat (dist b) (2*den b)).times (variableAt triLayout x))

def chord (b : ℕ) : Entry :=
  (rat ((first b : ℤ)+last b) (2^61)).plus
    ((rat ((last b : ℤ)-first b) (2^61)).times (variableAt pairLayout 0))

theorem product_eq (b : ℕ) (x : Fin 3) :
    Models triLayout (product b x) ((seg b).prod.affine x) :=
  let ⟨e,f,_,d,_⟩ := segment_eq b
  ((Models.rat _ _ (Nat.mul_pos (by decide : 0 < 2) d)).plus
    ((Models.rat _ _ (Nat.mul_pos (by decide : 0 < 2) d)).times (Models.variableAt x))).congr
      (by simp only [Span.affine,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,e,f])

theorem chord_eq (b : ℕ) :
    Models pairLayout (chord b) ((seg b).dist.toSpan.affine 0) :=
  let ⟨_,_,_,_,_,_,_,e,f,_⟩ := segment_eq b
  ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^61)).plus
    ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^61)).times (Models.variableAt 0))).congr
      (by simp only [Span.affine,Int.cast_add,Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,e,f])

def normalized (b : ℕ) (t : Entry) : Entry :=
  (rat (den b) (dist b)).times ((((integer 2).times t).minus (rat (low b) (den b))).minus
    (rat (high b) (den b)))

theorem normalized_eq (b : ℕ) {t : Entry} {u : Poly} (h : Models pairLayout t u) :
    Models pairLayout (normalized b t) (plug (normCoord (seg b).prod) u) :=
  let ⟨_,_,h₁,d,h₂,h₃,h₄,_⟩ := segment_eq b
  ((Models.rat (den b) _ h₁).times
    ((((Models.two.times h).minus (Models.rat _ _ d))).minus (Models.rat _ _ d))).congr
      (by simp only [plug,normCoord,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_sub,
        Polynomial.eval₂_X,Polynomial.eval₂_ofNat,Int.cast_natCast,h₂,h₃,h₄])

end T22.Labelled.Seal
