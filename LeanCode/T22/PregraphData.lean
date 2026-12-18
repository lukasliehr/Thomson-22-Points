import T22.ForceCrossEstimates
import T22.RankForce
import T22.FaceReduction

/-! Counts on a completed mesh. The side tags are supplied by mesh adjacency.
The two product intervals overlap. Each edge is shared among its twenty third points. -/
noncomputable section
namespace T22.Pregraph
open DrawingCounts Rank.TripleSum Rank.Zonal
open Finset CAP.Wsos

structure Side where
  e : Bool
  t : ℝ

def box (e : Bool) : ForceBern.Span :=
  if e then ⟨334,795⟩ else ⟨-1000,475⟩

def Side.allowed (x : Side) := (box x.e).contains x.t
def Side.normArg (x : Side) := 2*(box x.e).coord x.t - 1

def scale (z : ℤ) : ℝ := (z:ℝ)/2^49
def series (l : List ℤ) (u : ℝ) :=
  ∑ i ∈ range l.length, scale (l.getD i 0) * tV u i

structure Curve where
  num : List ℤ
  eps : ℤ

def Curve.approx (p : Curve) (x : Side) := series p.num x.normArg
def Curve.loss (p : Curve) := scale p.eps

abbrev Columns := List (List ℤ)
abbrev Split := Columns × Columns

def coeffs (P : Split) (e : Bool) (n : ℕ) : List ℤ :=
  (if e then P.2 else P.1).getD n []

def col (P : Split) (n : ℕ) (x : Side) : ℝ :=
  series (coeffs P x.e n) x.normArg

def sos (P : Split) (x : Side) : ℝ := ∑ n : Fin 3, col P n.val x ^ 2

theorem sos_nonneg (P : Split) (x : Side) : 0 ≤ sos P x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

structure Data where
  maxval : ℕ := 7
  row : DrawingCounts.Row
  rad : Bool → Curve
  inv : Bool → Curve
  st : Bool → List ℤ
  roots : List Split
  lowF : Split
  highF : Split
  commonF : Split
  transfer : List ℤ
  sector : ℤ
  weak : ℕ

def bit (x : Side) : ℝ := x.e.toNat
def nEdge (x y w : Side) : ℕ := x.e.toNat + y.e.toNat + w.e.toNat
def edgeSum (x y w : Side) : ℝ := bit x + bit y + bit w
def wedgeSum (x y w : Side) : ℝ := bit x*bit y + bit x*bit w + bit y*bit w
def triSum (x y w : Side) : ℝ := bit x*bit y*bit w

namespace Data

variable (D : Data)

def c : ℝ := D.row.constant
def a : ℝ := D.row.a
def b : ℝ := D.row.b
def g : ℝ := D.row.c
def d : ℝ := D.row.d
def l₀ : ℝ := D.row.loss0
def l₁ : ℝ := D.row.loss1
def l₂ : ℝ := D.row.loss2
def l₃ : ℝ := D.row.loss3
def z (i : Fin 26) : ℝ := scale (D.row.zonal.getD i.val 0)
def total (u : ℝ) := ∑ n : Fin 26, D.z n ^ 2 * Rank.Zonal.P (n.val+1) u
def mass := ∑ n : Fin 26, D.z n ^ 2

def amp (m : Fin 17) (r : Fin 25) (x : Side) : ℝ :=
  col (D.roots.getD m.val ([],[])) r.val x

def lo := sos D.lowF
def hi := sos D.highF
def common := sos D.commonF

def kernel (x y w : Side) : ℝ :=
  ∑ m, ∑ r, D.amp m r x * D.amp m r y * Q m x.t y.t w.t

def pair (x : Side) : ℝ :=
  (D.rad x.e).approx x - (D.rad x.e).loss -
    2 * D.kernel x x ⟨false,1⟩ - 2 * D.total x.t

def bound (e : Bool) :=
  ∑ k ∈ range (D.st e).length, |scale ((D.st e).getD k 0)|

def weight (x : Side) := series (D.st x.e) x.normArg

def correction (x y w : Side) : ℝ :=
  (w.t - x.t*y.t) * D.weight x * (D.inv y.e).approx y -
    D.bound x.e * (D.inv y.e).loss

def term (x y w : Side) : ℝ := D.kernel x y w - D.correction x y w

def mixed (x y w : Side) : ℝ :=
  D.term x y w + D.term y x w + D.term x w y + D.term w x y + D.term y w x + D.term w y x

def tax (x y w : Side) : ℝ :=
  (2*(bit x-4)/20 + bit y + bit w) * D.lo x +
  (2*((D.maxval:ℝ)-bit x)/20 - bit y - bit w) * D.hi x +
  (2/20 - bit y*bit w) * bit x * D.common x +
  bit x * (2/20 - bit y*bit w) * series D.transfer x.normArg

def affine (x y w : Side) : ℝ :=
  (D.a*edgeSum x y w/20 + D.b*triSum x y w + D.g*wedgeSum x y w + D.d/1540) / 2^49

def loss (n : ℕ) : ℝ :=
  (if n = 0 then D.l₀ else if n = 1 then D.l₁ else if n = 2 then D.l₂ else D.l₃) / (2^49*10^9)

def credit (x y w : Side) : ℝ :=
  D.affine x y w + D.loss (nEdge x y w) -
    (D.tax x y w + D.tax y x w + D.tax w x y)

def slack (x y w : Side) : ℝ :=
  -D.c/2^49 + (D.pair x + D.pair y + D.pair w)/20 + D.credit x y w - D.mixed x y w

def Plain : Prop :=
  ∀ x y w : Side, x.allowed → y.allowed → w.allowed →
    0 ≤ 1 + 2*x.t*y.t*w.t - x.t^2 - y.t^2 - w.t^2 → 0 ≤ D.slack x y w

structure Prepared : Prop where
  mass : D.mass = (D.row.squareSum:ℝ)/2^98
  approx : ∀ {x : Side}, x.allowed → (D.rad x.e).approx x - (D.rad x.e).loss ≤
    (1 + (1+x.t)*D.weight x) * (Real.sqrt (2-2*x.t))⁻¹
  deriv : ∀ {x : Side}, x.allowed →
    |(D.inv x.e).approx x - (Real.sqrt (2-2*x.t))⁻¹^3| ≤ (D.inv x.e).loss

end Data
end T22.Pregraph
