import T22.RefOrbitPrice
import CAP.Wsos.Weights

noncomputable section
namespace T22.WeakOrbit
open Labelled Labelled.Kronecker Entry MvPolynomial Finset
open CAP.Wsos (Params sqSum nmon monoGo nth sqSum_exists spreadDot)

structure Layout where
  p : Params
  valid : Sound p
  deg : p.d ≤ p.D
  bits : p.w0 = 56
  hi : 56 ≤ p.W

def small : Layout :=
  ⟨⟨768,37,45,361,8,4,0,0,0,0,0,56,0,0,0⟩,
    ⟨CAP.Wsos.layoutInj_8, by decide, by decide, by decide, by decide⟩,by decide,rfl,by decide⟩
def medium : Layout :=
  ⟨⟨896,56,66,661,10,5,0,0,0,0,0,56,0,0,0⟩,
    ⟨CAP.Wsos.layoutInj_10, by decide, by decide, by decide, by decide⟩,by decide,rfl,by decide⟩
def large : Layout :=
  ⟨⟨1024,79,91,1093,12,6,0,0,0,0,0,56,0,0,0⟩,
    ⟨CAP.Wsos.layoutInj_12, by decide, by decide, by decide, by decide⟩,by decide,rfl,by decide⟩

def Chart.layout (g : Chart) := if g.degree ≤ 4 then small else if g.degree = 5 then medium else large

structure Squares where
  deg : ℕ
  pos : List ℕ
  count : ℕ
  data : ℕ

namespace Squares
def mask (P : Params) (d : ℕ) :=
  nth (monoGo P.W (Nat.mul P.W P.k1) (Nat.mul P.W P.k2) (Nat.succ P.d) 1 1 1) d

def col (s : Squares) (i : ℕ) :=
  spreadDot 56 (CAP.mask 56) s.pos (CAP.slot (Nat.mul 56 s.pos.length) s.data i) 0

def read (s : Squares) (l : Layout) : Entry :=
  let d := min s.deg l.p.d
  let m := mask l.p d
  let z := nmon d * 2^55
  ⟨4^42,d+d,s.count * (z*z),sqSum (CAP.mask 56 * m) (2^55*m) s.col s.count⟩

theorem positive (s : Squares) (l : Layout) (x : Vector3) :
    ∃ a, At l.p x (s.read l) a ∧ 0 ≤ a :=
  let d := min s.deg l.p.d
  have hd : d ≤ l.p.d := min_le_right _ _
  have hw : 1 ≤ l.p.w0 := by rw [l.bits]; decide
  have hu : l.p.w0 ≤ l.p.W := l.bits.trans_le l.hi
  have h := l.valid
  have ⟨G,hB,hV,hG⟩ := sqSum_exists l.p h.layout h.first h.second h.size hw hu
    (hd.trans l.deg) s.col s.count
  have hm : mask l.p d = CAP.Wsos.monoN l.p d :=
    CAP.Wsos.nth_monos l.p (Nat.lt_succ_of_le hd)
  have he : CAP.Wsos.ev l.p G = (s.read l).num :=
    by rw [l.bits,←hm] at hV
       simpa only [read] using! hV.symm
  have hs : liftZ G = C ((s.read l).den : ℝ) * (C (1/4^42:ℝ) * liftZ G) :=
    by rw [← mul_assoc,← C_mul]; norm_num [read]
  have hb : CAP.Wsos.Bd G (s.read l).bound (s.read l).deg := by rw [l.bits] at hB; exact hB
  ⟨_,⟨C (1/4^42:ℝ) * liftZ G,⟨by norm_num [read],G,hb,he,hs⟩,rfl⟩,
    by simpa only [map_mul,eval_C] using!
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4^42) (hG ((eval x).comp liftZ)))⟩

end Squares

def scaled (z : ℤ) : Entry := rat z (2^48)
theorem scaled_at {P : Params} {x : Vector3} (z : ℤ) : At P x (scaled z) (wage z) :=
  (At.rat z (2^48) (by decide)).cong (by norm_num [wage])

def coeff (z i : ℕ) := Labelled.Factory.signed 64 z i
def univariate (w n : ℕ) (x : Entry) :=
  total (fun d => (scaled (coeff w d)).times (x.power d)) n
def uni (w n : ℕ) (x : ℝ) :=
  ∑ d ∈ range n, wage (coeff w d) * x ^ d

theorem uni_at {P : Params} {x : Vector3} {u : Entry} {a : ℝ}
    (w n : ℕ) (h : At P x u a) : At P x (univariate w n u) (uni w n a) :=
  At.total n fun d => (scaled_at _).times (h.power d)

def squareOne (l : List ℕ) (n : ℕ) (x : Entry) :=
  collect l fun w => (univariate w n x).power 2

theorem positive_one {P : Params} {x : Vector3} {u : Entry} {a : ℝ}
    (l : List ℕ) (n : ℕ) (h : At P x u a) :
    ∃ b, At P x (squareOne l n u) b ∧ 0 ≤ b :=
  ⟨(l.map fun w => (uni w n a)^2).sum,
   collect_at l (fun w _ => (uni_at w n h).power 2),
   List.sum_nonneg fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact sq_nonneg _⟩

end T22.WeakOrbit
