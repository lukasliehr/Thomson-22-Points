import T22.RefAxes

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial Factory Entry
open CAP.Wsos (Params)

def sharesAt (i j k : Label) (x : Entry) : Entry :=
  total (fun d => (rat (signed 56 (shareWord i j k) d) (2^42)).times (x.power d)) 11

def featureAt (i : Label) (k : Fin 6) (j : Label) (a : Fin 106) (x : Entry) : Entry :=
  if i = j then
    if k = 0 ∧ a = 0 then rat (-(rho i : ℤ)) (2^34) else integer 0
  else total (fun d => (rat (y i k j a d) (2^34)).times (x.power d)) (6-k.val)

def Coord (P : Params) (i j : Label) (x : Entry) (u : Poly) : Prop :=
  i ≠ j → Models P x (plug (normCoord (band i j).segment.prod) u)

theorem coord_swap {P : Params} {i j : Label} {x : Entry} {u : Poly} (h : Coord P i j x u) :
    Coord P j i x u :=
  fun e => by simpa only [band_swap j i] using h e.symm

theorem coord_x (i j : Label) (a : Fin 3) :
    Coord triples i j (variableAt triples a) ((band i j).segment.prod.affine a) :=
  fun _ => (Models.variableAt a).congr (norm_affine _ _).symm

theorem coord_one (P : Params) (i : Label) : Coord P i i (integer 0) 1 :=
  fun e => (e rfl).elim

theorem sharesAt_eq {P : Params} {i j : Label} (k : Label) {x : Entry} {u : Poly}
    (hij : i ≠ j) (h : Coord P i j x u) :
    Models P (sharesAt i j k x) (plug (sharePoly i j k) u) :=
  let v := normCoord (band i j).segment.prod
  (Models.total (q := fun d => C ((signed 56 (shareWord i j k) d : ℝ) / 2^42) * (plug v u)^d)
    11 fun d _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^42)).times ((h hij).power d)).congr
      (by simp only [Nat.cast_pow,Nat.cast_ofNat]; rfl)).congr
    (by simp only [sharePoly,plug,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,Polynomial.eval₂_pow]; rfl)

theorem featureAt_eq {P : Params} {i j : Label} (k : Fin 6) (a : Fin 106) {x : Entry} {u : Poly}
    (h : Coord P i j x u) :
    Models P (featureAt i k j a x) (plug ((factor rootFeatures i k).feature j a) u) :=
  if e : i = j then
    if z : k = 0 ∧ a = 0 then by
      simpa only [featureAt,if_pos e,if_pos z, factor, plug, Polynomial.eval₂_C, Int.cast_neg,
        Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using
          (Models.rat (P := P) (-(rho i : ℤ)) (2^34) (by norm_num)).congr
            (show C (↑(-(rho i : ℤ)) / (↑(2^34 : ℕ) : ℝ)) = (C (-(rho i : ℝ)/2^34) : Poly) by norm_num)
    else by simpa only [featureAt,if_pos e,if_neg z,factor,plug,Polynomial.eval₂_zero] using
      (Models.zero (P := P))
  else
    let v := normCoord (band i j).segment.prod
    have h' : Models P (total (fun d => (rat (y i k j a d) (2^34)).times (x.power d)) (6-k.val))
        (plug (rootFeatures i k j a) u) :=
      (Models.total (q := fun d => C ((y i k j a d : ℝ)/2^34) * (plug v u)^d)
        (6-k.val) fun d _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^34)).times
          ((h e).power d)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat]; rfl)).congr
            (by simp only [rootFeatures,plug,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
              Polynomial.eval₂_C,Polynomial.eval₂_pow]; rfl)
    by simpa only [featureAt,factor,if_neg e] using h'

def arc (u v w : Entry) : ℕ → Entry
  | 0 => integer 1
  | 1 => w.minus (u.times v)
  | k+2 => (((integer 2).times (w.minus (u.times v))).times (arc u v w (k+1))).minus
      ((((integer 1).minus (u.power 2)).times ((integer 1).minus (v.power 2))).times (arc u v w k))

theorem arc_eq {P : Params} {u v w : Entry} {U V W : Poly}
    (hu : Models P u U) (hv : Models P v V) (hw : Models P w W) :
    ∀ k, Models P (arc u v w k) (circle U V W k)
  | 0 => by simpa only [arc,circle] using (Models.one (P := P))
  | 1 => by simpa only [arc,circle] using hw.minus (hu.times hv)
  | k+2 => by simpa only [arc,circle] using
      (((Models.two.times (hw.minus (hu.times hv))).times (arc_eq hu hv hw (k+1))).minus
        (((Models.one.minus (hu.power 2)).times (Models.one.minus (hv.power 2))).times
          (arc_eq hu hv hw k)))

def cross (i j h : Label) (k : Fin 6) (x y : Entry) : Entry :=
  sumF fun a : Fin 106 => (featureAt i k j a x).times (featureAt i k h a y)

def root (i j h : Label) (u v w x y : Entry) : Entry :=
  sumF fun k : Fin 6 => (cross i j h k x y).times (arc u v w k.val)

theorem root_eq {P : Params} {i j h : Label} {u v w x y : Entry} {U V W : Poly}
    (hu : Models P u U) (hv : Models P v V) (hw : Models P w W)
    (hx : Coord P i j x U) (hy : Coord P i h y V) :
    Models P (root i j h u v w x y) ((forms candidate).data.rootPoly i j h U V W) :=
  (Models.sumF fun k : Fin 6 => (Models.sumF fun a : Fin 106 =>
    (featureAt_eq k a hx).times (featureAt_eq k a hy)).times (arc_eq hu hv hw k.val)).congr
      (by unfold Data.rootPoly forms candidate data factor
          simp [Matrix.one_apply])

end T22.Labelled.Kronecker
