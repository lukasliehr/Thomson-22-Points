import T22.ForceHoleData
import T22.ForceCrossEstimates
import T22.ForceCrossOrder

/-! C08. Two scalar inequalities for a pole with no charge.
The first two arguments of `two` are pole products. All three arguments
of `three` are products between real charges. -/
noncomputable section
namespace T22.ForceHole
open ForceCross (R scaled scl evalCheb encodeCheb cheb cheb_val encode_val scl_val)
open CAP.Wsos Rank.Zonal Finset

def pp : ForceBern.Span := ⟨-1000,817⟩
def rr : ForceBern.Span := ⟨-1000,795⟩

def vector (x : ℝ) : ℝ := (400*x + 41)/359
def upper : ℝ := 1839/1795

def count (p : Bool) := if p then 10 else 11

def amp (p f : Bool) (m r : ℕ) (x : ℝ) : ℝ :=
  let N := count p - m
  let A := bank p m
  let B := fun i => scaled ((A.getD i []).getD r 0)
  (∑ i ∈ range N, B i * tV (vector x) i) +
    if f then ∑ i ∈ range (A.length-N), B (N+i) * tV (vector x) i else 0

def K (p f g : Bool) (x y z : ℝ) : ℝ :=
  ∑ m : Fin (count p), ∑ r : Fin 14, amp p f m r x * amp p g m r y * Q m x y z

def col (p : Bool) (n j : ℕ) := scaled ((zon p n).getD j 0)
def M (p q : Bool) (n : ℕ) := ∑ j : Fin 3, col p n j * col q n j
def Z (p q : Bool) (x : ℝ) :=
  ∑ n : Fin 16, (M p q n * Rank.Zonal.P (n.val+1) x + (M p p n + M q q n)/44)

def capTerm (x : ℝ) := -(Z true false x + K true false false x x 1 + K false true true x x 1)

def ordinary (x : ℝ) :=
  evalCheb radial (vector x) - scaled errRad - evalCheb H (vector x) -
  Z false false x - 2 * K false false false x x 1

def coeff (f : Bool) := if f then W else S
def bound (f : Bool) :=
  ∑ j ∈ range (coeff f).length, |scaled ((coeff f).getD j 0)| * tV (if f then upper else (1:ℝ)) j

def penalty (f : Bool) (x y z : ℝ) :=
  (z-x*y)*evalCheb (coeff f) (vector x)*evalCheb inverse (vector y) +
    scaled errInv * bound f

def cross (x y z : ℝ) :=
  2 * K false false false x y z + penalty false x y z + penalty false y x z

def two (x y z : ℝ) :=
  capTerm x / 21 + capTerm y / 21 + evalCheb H (vector z) - scaled C2 -
    2 * K true false false x y z -
    2 * K false true false x z y - penalty true x z y -
    2 * K false true false y z x - penalty true y z x

def three (x y z : ℝ) :=
  ordinary x / 20 + ordinary y / 20 + ordinary z / 20 - scaled C3 -
    cross x y z - cross x z y - cross y z x

def twoBound : Prop :=
  ∀ x y z, pp.contains x → pp.contains y → rr.contains z →
    0 ≤ ForceBern.det x y z → 0 ≤ two x y z
def threeBound : Prop :=
  ∀ x y z, rr.contains x → rr.contains y → rr.contains z →
    0 ≤ ForceBern.det x y z → 0 ≤ three x y z

theorem Kswap (p f g : Bool) (x y z : ℝ) : K p f g x y z = K p g f y x z :=
  sum_congr rfl fun m _ => sum_congr rfl fun r _ =>
    by rw [ForceCross.qswap x y z, mul_comm (amp p f m r x)]

theorem cross_swap (x y z : ℝ) : cross x y z = cross y x z := by
  rw [cross,cross,Kswap false false false x y z]
  ring

theorem two_swap (x y z : ℝ) : two x y z = two y x z := by
  rw [two,two,Kswap true false false x y z]
  ring

theorem three_swap (x y z : ℝ) : three x y z = three y x z := by
  rw [three,three,cross_swap x y z]
  ring

theorem three_rotate (x y z : ℝ) : three x y z = three y z x := by
  rw [three,three,cross_swap y x z,cross_swap z x y]
  ring

theorem total : 185.2887219475 < 231 * scaled C2 + 1540 * scaled C3 := by
  norm_num [scaled, ForceCross.scale, C2,C3]

end T22.ForceHole
