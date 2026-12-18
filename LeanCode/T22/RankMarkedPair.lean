import T22.RankMarkedModel

noncomputable section
namespace T22.Labelled.Seal.Marked
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open CAP.Wsos (Params)
variable (g : Marked)

theorem leg_eq {u : Entry} {U : Poly} (h : Models pairLayout u U) :
    ∀ k, Models pairLayout (leg u k) (legendre U k)
  | 0 => by simpa only [leg,legendre] using (Models.one (P := pairLayout))
  | 1 => by simpa only [leg,legendre] using h
  | n+2 =>
    have a : Models pairLayout (rat 1 (n+2)) (C (((n:ℝ)+2)⁻¹)) :=
      (Models.rat _ _ (by omega : 0 < n+2)).congr (by simp)
    have b : Models pairLayout (integer (2*n+3)) (C (2*n+3:ℝ)) :=
      (Models.integer _).congr (by simp [map_ofNat])
    have c : Models pairLayout (integer (n+1)) (C ((n:ℝ)+1)) :=
      (Models.integer _).congr (by simp)
    by simpa only [leg,legendre] using (a.times
      (((b.times h).times (leg_eq h (n+1))).minus (c.times (leg_eq h n))))

def zonal (i j : Label) (u : Entry) : Entry :=
  total (fun l => (rat (g.zNum l i j) (4^42)).times (leg u l)) g.zOrders

theorem zonal_eq (ok : validStore g.rows = true) (i j : Label)
    {u : Entry} {U : Poly} (h : Models pairLayout u U) :
    Models pairLayout (g.zonal i j u) (g.forms.zonalPoly i j U) :=
  let t := fun l => C (gram (g.zMat l) 42 i j) * legendre U l
  (Models.total (q := t) g.zOrders fun l _ =>
    (((Models.rat (g.zNum l i j) (4^42) (by norm_num)).times (leg_eq h l)).congr
      (by simp only [t,z_eq g ok,Nat.cast_pow,Nat.cast_ofNat]))).congr
    ((Fin.sum_univ_eq_sum_range t g.zOrders).symm)

def shareSum (i j : Label) (x : Entry) : Entry :=
  sumF fun k : Label => if i ≠ k ∧ j ≠ k then g.sharesAt i j k x else integer 0

theorem shareSum_eq {i j : Label} {x : Entry} {U : Poly} (h : g.Good pairLayout i j x U) :
    Models pairLayout (g.shareSum i j x)
      (∑ k, if i ≠ k ∧ j ≠ k then plug (g.share i j k) U else 0) :=
  Models.sumF fun k : Label =>
    if e : i ≠ k ∧ j ≠ k then by simpa only [if_pos e] using g.sharesAt_eq k h
    else by simpa only [if_neg e] using (Models.zero (P := pairLayout))

def diagonalAt (i j : Label) (u x : Entry) : Entry :=
  let o := integer 1
  let z₀ := integer 0
  (((((g.rooted i i j o u u z₀ x).plus (g.rooted i j i u o u x z₀)).plus
    (g.rooted i j j u u o x x)).plus (g.rooted j j i o u u z₀ x)).plus
      (g.rooted j i j u o u x z₀)).plus (g.rooted j i i u u o x x)

def kAt (i j : Label) (u x : Entry) : Entry :=
  ((g.shareSum i j x).plus (g.diagonalAt i j u x)).plus
    ((integer 2).times (g.zonal i j u))

theorem kAt_eq (ok : validStore g.rows = true) {i j : Label} {u x : Entry} {U : Poly}
    (hu : Models pairLayout u U) (hx : g.Good pairLayout i j x U) :
    Models pairLayout (g.kAt i j u x) (g.forms.pairPoly Zero i j U) :=
  have hi := g.at_root i
  have hj := g.at_root j
  have hy := g.swap hx
  have hr := (((((g.rooted_eq ok Models.one hu hu hi hx).plus (g.rooted_eq ok hu Models.one hu hx hi)).plus
    (g.rooted_eq ok hu hu Models.one hx hx)).plus (g.rooted_eq ok Models.one hu hu hj hy)).plus
      (g.rooted_eq ok hu Models.one hu hy hj)).plus (g.rooted_eq ok hu hu Models.one hy hy)
  (((g.shareSum_eq hx).plus hr).plus (Models.two.times (g.zonal_eq ok i j hu))).congr
    (by rw [Data.pairPoly,show plug (Zero i j) U = 0 by simp [Zero,plug],sub_zero]; rfl)

end T22.Labelled.Seal.Marked
