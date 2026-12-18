import T22.RefTriple

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial Factory Entry

def zoneEntry (l : Fin 11) (i j : Label) : Entry :=
  sumF fun c : Label => rat (z l i c * z l j c) (4^34)

theorem zoneEntry_eq (l : Fin 11) (i j : Label) :
    Models pairs (zoneEntry l i j) (C (gram (z l) 34 i j)) :=
  (Models.sumF fun c : Label => (Models.rat (z l i c * z l j c) (4^34) (by norm_num))).congr
    (by simp only [gram_entry,Finset.sum_div,map_sum,Int.cast_mul,Nat.cast_pow,Nat.cast_ofNat])

def leg (a : Entry) : ℕ → Entry
  | 0 => integer 1
  | 1 => a
  | n+2 => (rat 1 (n+2)).times
      ((((integer (2*n+3)).times a).times (leg a (n+1))).minus
       ((integer (n+1)).times (leg a n)))

theorem leg_eq {u : Entry} {U : Poly} (h : Models pairs u U) :
    ∀ k, Models pairs (leg u k) (legendre U k)
  | 0 => by simpa only [leg,legendre] using (Models.one (P := pairs))
  | 1 => by simpa only [leg,legendre] using h
  | n+2 =>
    have a : Models pairs (rat 1 (n+2)) (C (((n:ℝ)+2)⁻¹)) :=
      (Models.rat _ _ (by omega : 0 < n+2)).congr (by simp)
    have b : Models pairs (integer (2*n+3)) (C (2*n+3:ℝ)) :=
      (Models.integer _).congr (by simp [map_ofNat])
    have c : Models pairs (integer (n+1)) (C ((n:ℝ)+1)) :=
      (Models.integer _).congr (by simp)
    by simpa only [leg,legendre] using (a.times
      (((b.times h).times (leg_eq h (n+1))).minus (c.times (leg_eq h n))))

def zonalAt (i j : Label) (u : Entry) : Entry :=
  sumF fun l : Fin 11 => (zoneEntry l i j).times (leg u l.val)

theorem zonalAt_eq (i j : Label) {u : Entry} {U : Poly} (h : Models pairs u U) :
    Models pairs (zonalAt i j u) ((forms candidate).data.zonalPoly i j U) :=
  Models.sumF fun l : Fin 11 => (zoneEntry_eq l i j).times (leg_eq h l.val)

def extra (i j : Label) (u : Entry) : Entry :=
  (((u.minus (rat (Reference.centerNum i j) (2^40))).power 2).neg).times (rat 1 4000)

theorem extra_eq (i j : Label) {u : Entry} {U : Poly} (h : Models pairs u U) :
    Models pairs (extra i j u) (plug (penaltyExtra Reference.center i j) U) :=
  have hc : Models pairs (rat (Reference.centerNum i j) (2^40)) (C (Reference.center i j)) :=
    (Models.rat _ _ (by norm_num : 0 < (2:ℕ)^40)).congr
      (by simp only [Reference.center,Nat.cast_pow,Nat.cast_ofNat])
  ((((h.minus hc).power 2).neg).times (Models.rat 1 4000 (by norm_num))).congr
    (by simp only [penaltyExtra,plug,Polynomial.eval₂_mul,Polynomial.eval₂_neg,Polynomial.eval₂_pow,
       Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_X,Int.cast_one,Nat.cast_ofNat])

def shareSum (i j : Label) (x : Entry) : Entry :=
  sumF fun k : Label => if i ≠ k ∧ j ≠ k then sharesAt i j k x else integer 0

theorem shareSum_eq {i j : Label} (hij : i ≠ j) {x : Entry} {U : Poly} (h : Coord pairs i j x U) :
    Models pairs (shareSum i j x)
      (∑ k, if i ≠ k ∧ j ≠ k then plug (sharePoly i j k) U else 0) :=
  Models.sumF fun k : Label =>
    if e : i ≠ k ∧ j ≠ k then by simpa only [if_pos e] using sharesAt_eq k hij h
    else by simpa only [if_neg e] using (Models.zero (P := pairs))

def diagonalAt (i j : Label) (u x : Entry) : Entry :=
  let o := integer 1
  let z₀ := integer 0
  (((((root i i j o u u z₀ x).plus (root i j i u o u x z₀)).plus
    (root i j j u u o x x)).plus (root j j i o u u z₀ x)).plus
      (root j i j u o u x z₀)).plus (root j i i u u o x x)

def kAt (i j : Label) (u x : Entry) : Entry :=
  (((shareSum i j x).plus (diagonalAt i j u x)).plus
    ((integer 2).times (zonalAt i j u))).minus (extra i j u)

theorem kAt_eq {i j : Label} (hij : i ≠ j) {u x : Entry} {U : Poly}
    (hu : Models pairs u U) (hx : Coord pairs i j x U) :
    Models pairs (kAt i j u x) ((forms candidate).data.pairPoly (penaltyExtra Reference.center) i j U) :=
  have hi := coord_one pairs i
  have hj := coord_one pairs j
  have hy := coord_swap hx
  have hr := (((((root_eq Models.one hu hu hi hx).plus (root_eq hu Models.one hu hx hi)).plus
    (root_eq hu hu Models.one hx hx)).plus (root_eq Models.one hu hu hj hy)).plus
      (root_eq hu Models.one hu hy hj)).plus (root_eq hu hu Models.one hy hy)
  (((shareSum_eq hij hx).plus hr).plus ((Models.two).times (zonalAt_eq i j hu))).minus (extra_eq i j hu)

def pairDifference (i j : Label) : Entry :=
  let r := chord (band i j)
  let u := (integer 1).minus ((rat 1 2).times (r.power 2))
  let x := normalized (band i j) u
  ((integer 1).minus (r.times (kAt i j u x))).minus (pairRight i j)

def pairPass (i j : Label) : Bool := (pairDifference i j).verify pairs

theorem pair_sound {i j : Label} (hij : i ≠ j) (ok : pairPass i j = true) :
    (sheet (forms candidate)).PairCheck (penaltyExtra Reference.center) i j :=
  have hr := chord_eq (band i j)
  have hh : Models pairs (rat 1 2) (C (1/2 : ℝ)) :=
    (Models.rat _ _ (by norm_num : 0 < (2:ℕ))).congr (by norm_num)
  have hu := Models.one.minus (hh.times (hr.power 2))
  have hd := (Models.one.minus (hr.times (kAt_eq hij hu
    (fun _ => normalized_eq (band i j) hu)))).minus (pairRight_correct i j)
  sub_eq_zero.mp (hd.verify pairs_sound ok)

end T22.Labelled.Kronecker
