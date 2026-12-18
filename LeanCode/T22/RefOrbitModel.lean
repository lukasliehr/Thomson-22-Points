import T22.RefOrbitMean
import T22.RefOrbitStore
import T22.RankMarkedPair

/-! The degree-twelve witness has one constant feature followed by
six features at each of 21 other vertices. The shorter witnesses
use zero padding on this same 127-column layout. -/
noncomputable section
namespace T22.WeakOrbit
open Labelled Labelled.Kronecker Entry MvPolynomial Labelled.Factory Finset
open Labelled.Seal (pairLayout)
open Labelled.Seal.Marked (segment segment_swap)
open CAP.Wsos (Params)
set_option maxHeartbeats 1200000

structure Chart where
  word : ℕ
  degree : ℕ
  rows : Store
  rowIndex : List ℕ
  zIndex : ℕ

namespace Chart
variable (g : Chart)
def orders := g.degree+1
def zOrders (_g : Chart) := 11

def index (i j : Label) (k d : ℕ) : ℕ :=
  CAP.slot 16 (g.rowIndex.getD i.val 0) (j.val*49+k*7+d)

def y (i j : Label) (k d : ℕ) := load g.rows (g.index i j k d)
def z (l : ℕ) (i : Label) := load g.rows (CAP.slot 16 g.zIndex (l*22+i.val))

def count (i j : Label) (k : ℕ) : ℕ :=
  if i ∈ roots then (if i = j then if k = 0 then 1 else 0 else g.degree+1-k) else 0

def norm (q : ℕ) (i j : Label) : Uni :=
  if i = j then 0 else normCoord (segment q i j)

def feat (i j : Label) (k : ℕ) (r : Fin 127) : Uni :=
  ∑ d ∈ range (g.count i j k), Polynomial.C ((entry (g.y i j k d) r.val : ℝ)/2^42) *
    norm g.word i j ^ d

def root (i : Label) (k : ℕ) : Angular where
  n := 127
  F := 1
  positive := Matrix.PosSemidef.one
  feature j := g.feat i j k

def zMat (l : ℕ) : Matrix Label (Fin 127) ℤ := fun i r => entry (g.z l i) r.val

def forms : Data where
  nk := g.orders
  block i k := g.root i k.val
  nz := g.zOrders
  Z l := gram (g.zMat l.val) 42
  psd l := gram_psd (g.zMat l.val) 42
  share := fun _ _ _ => 0

def Zero : Label → Label → Uni := fun _ _ => 0

def Good (P : Params) (i j : Label) (x : Entry) (u : Poly) : Prop :=
  Models P x (plug (norm g.word i j) u)

theorem swap {P : Params} {i j : Label} {x : Entry} {u : Poly} (h : g.Good P i j x u) :
    g.Good P j i x u :=
  by simpa only [Good,norm,segment_swap g.word j i,eq_comm (a := j) (b := i)] using h

theorem at_axis (P : Params) {i j : Label} (h : i ≠ j) (a : Fin 3) :
    g.Good P i j (variableAt P a) ((segment g.word i j).affine a) :=
  (Models.variableAt a).congr (by rw [norm,if_neg h,norm_affine])

theorem at_root (i : Label) : g.Good pairLayout i i (integer 0) 1 :=
  Models.zero.congr (by simp [norm,plug])

def gramTerm (i j h : Label) (k d e : ℕ) : ℤ :=
  dot (g.y i j k d) (g.y i h k e)

def bilinear (i j h : Label) (k : ℕ) (x y : Entry) : Entry :=
  total (fun d => total (fun e =>
    ((rat (g.gramTerm i j h k d e) (4^42)).times (x.power d)).times (y.power e))
      (g.count i h k)) (g.count i j k)

def rooted (i j h : Label) (u v w x y : Entry) : Entry :=
  total (fun k => (g.bilinear i j h k x y).times (arc u v w k)) g.orders


theorem sum_metric (a b : ℕ → ℤ) (x y : Poly) :
    (∑ r : Fin 127, (C ((a r.val : ℝ) / 2^42) * x) * (C ((b r.val : ℝ) / 2^42) * y)) =
      C ((↑(∑ i ∈ range 127, a i * b i) : ℝ) / 4^42) * x * y :=
  have h : (4:ℝ)^42 = 2^42 * 2^42 := by norm_num
  have e (r : Fin 127) :
      (C ((a r.val : ℝ) / 2^42) * x) * (C ((b r.val : ℝ) / 2^42) * y) =
      C (((a r.val : ℝ) * b r.val) / 4^42) * x * y := by
    rw [h,← div_mul_div_comm, map_mul]; ring
  by rw [← Fin.sum_univ_eq_sum_range (fun i => a i*b i) 127]
     simp only [e,Int.cast_sum,Int.cast_mul,sum_div,map_sum,sum_mul]

theorem product_sum {A : Type} [CommRing A] (n m : ℕ)
    (a b : Fin 127 → ℕ → A) :
    (∑ r, (∑ d ∈ range n, a r d) * (∑ e ∈ range m, b r e)) =
      ∑ d ∈ range n, ∑ e ∈ range m, ∑ r, a r d * b r e :=
  calc
    _ = ∑ r, ∑ d ∈ range n, ∑ e ∈ range m, a r d * b r e :=
      by simp only [sum_mul]; simp only [mul_sum]
    _ = ∑ d ∈ range n, ∑ r, ∑ e ∈ range m, a r d * b r e := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem feature_poly (i j : Label) (k : ℕ) (a : Fin 127) (U : Poly) :
    plug (g.feat i j k a) U =
    ∑ d ∈ range (g.count i j k),
      C ((entry (g.y i j k d) a.val : ℝ)/2^42) * (plug (norm g.word i j) U)^d :=
  by simp only [feat,plug,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
       Polynomial.eval₂_C,Polynomial.eval₂_pow]

theorem gram_eq (ok : validStore g.rows = true) (i j h : Label) (k d e : ℕ) (u v : Poly) :
    (∑ r : Fin 127, (C ((entry (g.y i j k d) r.val : ℝ)/2^42)*u) *
      (C ((entry (g.y i h k e) r.val : ℝ)/2^42)*v)) =
      C ((g.gramTerm i j h k d e : ℝ)/4^42)*u*v :=
  have a : Row.Facts (g.y i j k d) := load_ok ok _
  have b : Row.Facts (g.y i h k e) := load_ok ok _
  by rw [gramTerm, Row.dot_correct a b]
     exact sum_metric _ _ u v

theorem bilinear_eq (ok : validStore g.rows = true) {P : Params} {i j h : Label}
    (k : ℕ) {x v : Entry} {U V : Poly} (hx : g.Good P i j x U) (hv : g.Good P i h v V) :
    Models P (g.bilinear i j h k x v)
      (∑ r : Fin 127, plug (g.feat i j k r) U * plug (g.feat i h k r) V) :=
  let u := plug (norm g.word i j) U
  let w := plug (norm g.word i h) V
  let A := fun r : Fin 127 => fun d => C ((entry (g.y i j k d) r.val : ℝ)/2^42)*u^d
  let B := fun r : Fin 127 => fun e => C ((entry (g.y i h k e) r.val : ℝ)/2^42)*w^e
  let T := fun d e => ∑ r : Fin 127, A r d * B r e
  let n := g.count i j k
  let m := g.count i h k
  have hp : Models P (g.bilinear i j h k x v) (∑ d ∈ range n, ∑ e ∈ range m, T d e) :=
    Models.total (q := fun d => ∑ e ∈ range m, T d e) n fun d _ =>
      Models.total (q := T d) m fun e _ =>
        ((((Models.rat (g.gramTerm i j h k d e) (4^42) (by norm_num)).times
          (Models.power hx d)).times (Models.power hv e)).congr
            ((show C ((g.gramTerm i j h k d e : ℝ) / (↑(4^42 : ℕ) : ℝ)) * u^d * w^e =
               C ((g.gramTerm i j h k d e : ℝ) / 4^42) * u^d * w^e by simp only [Nat.cast_pow,Nat.cast_ofNat]).trans
              (g.gram_eq ok i j h k d e (u^d) (w^e)).symm))
  hp.congr ((product_sum n m A B).symm.trans
    (sum_congr rfl fun a _ => congrArg₂ (· * ·)
      (g.feature_poly i j k a U).symm (g.feature_poly i h k a V).symm))

theorem rooted_eq (ok : validStore g.rows = true) {P : Params} {i j h : Label}
    {u v w x y : Entry} {U V W : Poly} (hu : Models P u U) (hv : Models P v V) (hw : Models P w W)
    (hx : g.Good P i j x U) (hy : g.Good P i h y V) :
    Models P (g.rooted i j h u v w x y) (g.forms.rootPoly i j h U V W) :=
  let t := fun k => (∑ r : Fin 127, plug (g.feat i j k r) U *
      plug (g.feat i h k r) V) * circle U V W k
  (Models.total (q := t) g.orders fun k _ =>
      (g.bilinear_eq ok k hx hy).times (arc_eq hu hv hw k)).congr
    ((Fin.sum_univ_eq_sum_range t g.orders).symm.trans
      (by unfold Data.rootPoly forms root
          simp [Matrix.one_apply,t]))

def zNum (l : ℕ) (i j : Label) : ℤ := dot (g.z l i) (g.z l j)

theorem z_eq (ok : validStore g.rows = true) (l : ℕ) (i j : Label) :
    gram (g.zMat l) 42 i j = (g.zNum l i j : ℝ)/4^42 :=
  have a : Row.Facts (g.z l i) := load_ok ok _
  have b : Row.Facts (g.z l j) := load_ok ok _
  by rw [zNum,Row.dot_correct a b,gram_entry,← Fin.sum_univ_eq_sum_range
      (fun a => entry (g.z l i) a * entry (g.z l j) a) 127]
     simp only [zMat,Int.cast_sum,Int.cast_mul]



def mixed (i j h : Label) (u v w x y : Entry) : Entry :=
  if i ∈ roots then g.rooted i j h u v w x y else integer 0

theorem mixed_eq (ok : validStore g.rows = true) {P : Params} {i j h : Label}
    {u v w x y : Entry} {U V W : Poly} (hu : Models P u U) (hv : Models P v V) (hw : Models P w W)
    (hx : g.Good P i j x U) (hy : g.Good P i h y V) :
    Models P (g.mixed i j h u v w x y) (g.forms.rootPoly i j h U V W) := by
  by_cases e : i ∈ roots
  · rw [mixed,if_pos e]; exact g.rooted_eq ok hu hv hw hx hy
  · rw [mixed,if_neg e]
    exact Models.zero.congr (by simp [Data.rootPoly,forms,root,feat,count,e,plug])

def zonal (i j : Label) (u : Entry) : Entry :=
  total (fun l => (rat (g.zNum l i j) (4^42)).times (leg u l)) g.zOrders

theorem zonal_eq (ok : validStore g.rows = true) (i j : Label)
    {u : Entry} {U : Poly} (h : Models pairLayout u U) :
    Models pairLayout (g.zonal i j u) (g.forms.zonalPoly i j U) :=
  let t := fun l => C (gram (g.zMat l) 42 i j) * legendre U l
  (Models.total (q := t) g.zOrders fun l _ =>
    (((Models.rat (g.zNum l i j) (4^42) (by norm_num)).times (Labelled.Seal.Marked.leg_eq h l)).congr
      (by simp only [t,z_eq g ok,Nat.cast_pow,Nat.cast_ofNat]))).congr
    ((Fin.sum_univ_eq_sum_range t g.zOrders).symm)

def diagonalAt (i j : Label) (u x : Entry) : Entry :=
  let o := integer 1
  let z₀ := integer 0
  (((((g.mixed i i j o u u z₀ x).plus (g.mixed i j i u o u x z₀)).plus
    (g.mixed i j j u u o x x)).plus (g.mixed j j i o u u z₀ x)).plus
      (g.mixed j i j u o u x z₀)).plus (g.mixed j i i u u o x x)

def kAt (i j : Label) (u x : Entry) : Entry :=
  (g.diagonalAt i j u x).plus
    ((integer 2).times (g.zonal i j u))

theorem kAt_eq (ok : validStore g.rows = true) {i j : Label} {u x : Entry} {U : Poly}
    (hu : Models pairLayout u U) (hx : g.Good pairLayout i j x U) :
    Models pairLayout (g.kAt i j u x) (g.forms.pairPoly Zero i j U) :=
  have hi := g.at_root i
  have hj := g.at_root j
  have hy := g.swap hx
  have hr := (((((g.mixed_eq ok Models.one hu hu hi hx).plus (g.mixed_eq ok hu Models.one hu hx hi)).plus
    (g.mixed_eq ok hu hu Models.one hx hx)).plus (g.mixed_eq ok Models.one hu hu hj hy)).plus
      (g.mixed_eq ok hu Models.one hu hy hj)).plus (g.mixed_eq ok hu hu Models.one hy hy)
  (hr.plus (Models.two.times (g.zonal_eq ok i j hu))).congr
    (by simp [Data.pairPoly,forms,Zero,plug])


end Chart
end T22.WeakOrbit
