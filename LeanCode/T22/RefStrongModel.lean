import T22.RefStrongRow

/-! Analytic quantities represented by the compact all-contact data.
All polynomials are in normalized coordinates on their own pair interval.
The order-zero coefficient at the root label stores the constant vector. -/
noncomputable section
namespace T22.Labelled.Seal
open T22.Labelled.Kronecker Entry MvPolynomial Factory Finset
open CAP.Wsos (Params)
open scoped RealInnerProductSpace

structure Case where
  q : ℕ
  degree : ℕ
  orders : ℕ
  zOrders : ℕ
  rows : Store
  rowIndex : List ℕ
  zIndex : ℕ
  shareWords : List (List ℕ)
  shareIndex : List ℕ
  minor : List (List ℕ)
  minorIndex : ℕ
  blocks : List (List ℕ)
  squareIndex : List ℕ
  coeff : List (List ℕ)
  led : Ledger

namespace Case
variable (g : Case)

def index (i j : Label) (k d : ℕ) : ℕ :=
  CAP.slot 16 (g.rowIndex.getD i.val 0) (j.val*25+k*5+d)

def y (i j : Label) (k d : ℕ) := load g.rows (g.index i j k d)
def z (l : ℕ) (i : Label) := load g.rows (CAP.slot 16 g.zIndex (l*22+i.val))

def count (i j : Label) (k : ℕ) : ℕ :=
  if i = j then if k = 0 then 1 else 0 else g.degree+1-k

def norm (q : ℕ) (i j : Label) : Uni :=
  if i = j then 0 else normCoord (segment q i j).prod

def feat (i j : Label) (k : ℕ) (r : Fin 106) : Uni :=
  ∑ d ∈ range (g.count i j k), Polynomial.C ((entry (g.y i j k d) r.val : ℝ)/2^34) *
    norm g.q i j ^ d

def root (i : Label) (k : ℕ) : Angular where
  n := 106
  F := 1
  positive := Matrix.PosSemidef.one
  feature j := g.feat i j k

def zMat (l : ℕ) : Matrix Label (Fin 106) ℤ := fun i r => entry (g.z l i) r.val

def shareWord (i j k : Label) :=
  pick g.shareWords (lookup g.shareIndex (min i j) (max i j) k.val)

def share (i j k : Label) : Uni :=
  ∑ d ∈ range (2*g.degree+1),
    Polynomial.C ((signed 56 (g.shareWord i j k) d : ℝ)/2^42) *
    norm g.q i j ^ d

def forms : Data where
  nk := g.orders
  block i k := g.root i k.val
  nz := g.zOrders
  Z l := gram (g.zMat l.val) 42
  psd l := gram_psd (g.zMat l.val) 42
  share := g.share

def Zero : Label → Label → Uni := fun _ _ => 0

def Good (P : Params) (i j : Label) (x : Entry) (u : Poly) : Prop :=
  Models P x (plug (norm g.q i j) u)

theorem swap {P : Params} {i j : Label} {x : Entry} {u : Poly} (h : g.Good P i j x u) :
    g.Good P j i x u :=
  by simpa only [Good,norm,segment,tag_swap g.q j i,eq_comm (a := j) (b := i)] using h

theorem at_axis {i j : Label} (h : i ≠ j) (a : Fin 3) :
    g.Good triLayout i j (variableAt triLayout a) ((segment g.q i j).prod.affine a) :=
  (Models.variableAt a).congr (by rw [norm,if_neg h,norm_affine])

theorem at_root (i : Label) : g.Good pairLayout i i (integer 0) 1 :=
  Models.zero.congr (by simp [norm,plug])

theorem at_chord {i j : Label} (e : i ≠ j) {t : Entry} {u : Poly} (h : Models pairLayout t u) :
    g.Good pairLayout i j (Seal.normalized (tag g.q i j) t) u :=
  (Seal.normalized_eq _ h).congr (by rw [norm,if_neg e]; rfl)

def sharesAt (i j k : Label) (x : Entry) : Entry :=
  total (fun d => (rat (signed 56 (g.shareWord i j k) d) (2^42)).times (x.power d)) (2*g.degree+1)

theorem sharesAt_eq {P : Params} {i j : Label} (k : Label) {x : Entry} {u : Poly}
    (h : g.Good P i j x u) : Models P (g.sharesAt i j k x) (plug (g.share i j k) u) :=
  let v := norm g.q i j
  (Models.total (q := fun d => C ((signed 56 (g.shareWord i j k) d : ℝ) / 2^42) * (plug v u)^d)
    (2*g.degree+1) fun d _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^42)).times
      (Models.power h d)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat]; rfl)).congr
    (by simp only [share,plug,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
      Polynomial.eval₂_C,Polynomial.eval₂_pow]; rfl)

def gramTerm (i j h : Label) (k d e : ℕ) : ℤ :=
  Fast.dot (g.y i j k d) (g.y i h k e)

def bilinear (i j h : Label) (k : ℕ) (x y : Entry) : Entry :=
  total (fun d => total (fun e =>
    ((rat (g.gramTerm i j h k d e) (4^34)).times (x.power d)).times (y.power e))
      (g.count i h k)) (g.count i j k)

def rooted (i j h : Label) (u v w x y : Entry) : Entry :=
  total (fun k => (g.bilinear i j h k x y).times (arc u v w k)) g.orders

end Case
end T22.Labelled.Seal
