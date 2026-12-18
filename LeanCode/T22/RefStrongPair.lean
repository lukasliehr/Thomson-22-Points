import T22.RefStrongRoot

noncomputable section
namespace T22.Labelled.Seal.Case
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open CAP.Wsos (Params)
variable (g : Case)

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

def minorWord (i j : Label) := pick g.minor (CAP.slot 8 g.minorIndex (22*i.val+j.val))

def mini (i j : Label) (a : ℕ) : Entry :=
  total (fun d =>
    (rat (signed 64 (g.minorWord i j) (g.zOrders*a+d)) (2^42)).times
      ((variableAt pairLayout 0).power d)) g.zOrders

def penalty (i j : Label) : Entry :=
  total (fun a => (wt pairLayout (integer 0) (if a < g.zOrders then .lo 0 else .hi 0)).times
    ((g.mini i j a).power 2)) (2*g.zOrders)

def minorPoly (i j : Label) (a : ℕ) : Poly :=
  ∑ d ∈ Finset.range g.zOrders,
    C ((signed 64 (g.minorWord i j) (g.zOrders*a+d) : ℝ)/2^42) * X 0^d

theorem mini_eq (i j : Label) (a : ℕ) : Models pairLayout (g.mini i j a) (g.minorPoly i j a) :=
  Models.total (q := fun d => C ((signed 64 (g.minorWord i j) (g.zOrders*a+d) : ℝ)/2^42) * X 0^d)
    g.zOrders fun d _ =>
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^42)).times
        ((Models.variableAt 0).power d)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def penaltyPoly (i j : Label) : Poly :=
  ∑ a ∈ Finset.range (2*g.zOrders), Weight.poly 0
    (if a < g.zOrders then .lo 0 else .hi 0) * g.minorPoly i j a ^ 2

theorem penalty_eq (i j : Label) : Models pairLayout (g.penalty i j) (g.penaltyPoly i j) :=
  Models.total (q := fun a => Weight.poly 0 (if a < g.zOrders then .lo 0 else .hi 0) *
    g.minorPoly i j a ^ 2) _ fun a _ =>
      (Models.zero.wt _).times ((g.mini_eq i j a).power 2)

theorem nonneg (i j : Label) {x : Vector3} (hx : Cube x) :
    0 ≤ eval x (g.penaltyPoly i j) := by
  simp only [penaltyPoly,map_sum,map_mul,map_pow]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (Weight.nonneg hx (by simp) _) (sq_nonneg _)

def pairDifference (i j : Label) : Entry :=
  let b := tag g.q i j
  let r := Seal.chord b
  let u := (integer 1).minus ((rat 1 2).times (r.power 2))
  let x := Seal.normalized b u
  ((integer 1).minus (r.times (g.kAt i j u x))).minus (g.penalty i j)

theorem pair_eq (ok : validStore g.rows = true) {i j : Label} (hij : i ≠ j) :
    let r := (segment g.q i j).dist.toSpan.affine 0
    Models pairLayout (g.pairDifference i j)
      (1 - r * g.forms.pairPoly Zero i j (1 - C (1/2 : ℝ) * r^2) - g.penaltyPoly i j) :=
  have hr := Seal.chord_eq (tag g.q i j)
  have hh : Models pairLayout (rat 1 2) (C (1/2 : ℝ)) :=
    (Models.rat _ _ (by norm_num : 0 < (2:ℕ))).congr (by norm_num)
  have hu := Models.one.minus (hh.times (hr.power 2))
  (Models.one.minus (hr.times (g.kAt_eq ok hu (g.at_chord hij hu)))).minus (g.penalty_eq i j)

end T22.Labelled.Seal.Case
