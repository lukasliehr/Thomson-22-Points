import T22.RankCalPower
import T22.RankCalCertified

/-! Exact chord coefficients of the extra stationary term. Positives
and negatives are accumulated separately to keep the univariate
checks in primitive natural arithmetic. -/
noncomputable section
namespace T22.Price.Cal.Core
open Rank
open Rank.Direct.Curve (Power)
open T22.Price.Lanes (Box left right)
open Finset CAP CAP.Enum
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def numerator (p : Power) (a b : ℤ) : Column :=
  (plus (plus (plus (mix (p.coeff 0 * grid^18) (mon1 a b)) (mix (p.coeff 1 * grid^16) (mon3 a b))) (plus (mix (p.coeff 2 * grid^14) (mon5 a b)) (plus (mix (p.coeff 3 * grid^12) (mon7 a b)) (mix (p.coeff 4 * grid^10) (mon9 a b))))) (plus (plus (mix (p.coeff 5 * grid^8) (mon11 a b)) (mix (p.coeff 6 * grid^6) (mon13 a b))) (plus (mix (p.coeff 7 * grid^4) (mon15 a b)) (plus (mix (p.coeff 8 * grid^2) (mon17 a b)) (mix (p.coeff 9 * grid^0) (mon19 a b))))))

theorem ev_numExtra {a b : ℤ} {p : Power} {v : Scalar.Kind} {x y r : ℝ}
    (ht : Square.test p v = true) (hs : x+y = 1) (hr : a*x+b*y = grid*r) :
    ev x y (numerator p a b) = (grid:ℝ)^19 * r * (p.d*Direct.amount v (1-r^2/2)) := by
  rw [← Square.correct ht r]
  simp only [numerator,ev_plus,ev_mix,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    mon1_eval, mon3_eval, mon5_eval, mon7_eval, mon9_eval, mon11_eval, mon13_eval, mon15_eval, mon17_eval, mon19_eval,
    hs,hr,eval9,sum_range_succ,sum_range_zero]
  norm_num
  ring

end T22.Price.Cal.Core
namespace T22.Price.Cal.Coeff
open Rank
open Rank.Direct.Curve (Power)
open T22.Price.Lanes (Box left right)
open Core CAP CAP.Enum
set_option maxHeartbeats 6000000

def main (p : Power) (i : ℕ) := slot 320 p.raw i
def bias (_ : ℕ) := (2:ℕ)^319

theorem coeff_eq (p : Power) (i : ℕ) : (main p i:ℤ) - bias i = p.coeff i := by
  change (slot 320 p.raw i : ℤ) - ((2:ℕ)^319:ℕ) = _
  rw [show ((2:ℕ)^319) = 1 <<< (320-1) by decide +kernel]
  rfl

def accum (s : ℕ) (c f : ℕ → ℕ) :=
  (c 0 * s^18) * f 1 +
  (c 1 * s^16) * f 3 +
  (c 2 * s^14) * f 5 +
  (c 3 * s^12) * f 7 +
  (c 4 * s^10) * f 9 +
  (c 5 * s^8) * f 11 +
  (c 6 * s^6) * f 13 +
  (c 7 * s^4) * f 15 +
  (c 8 * s^2) * f 17 +
  (c 9 * s^0) * f 19

private theorem diff (s : ℕ) (g : ℤ) (a b f : ℕ → ℕ) (p m : ℕ → ℤ)
    (hg : (s:ℤ) = g)
    (h0 : (f 1:ℤ) = m 1) (u0 : (a 0:ℤ) - b 0 = p 0)
    (h1 : (f 3:ℤ) = m 3) (u1 : (a 1:ℤ) - b 1 = p 1)
    (h2 : (f 5:ℤ) = m 5) (u2 : (a 2:ℤ) - b 2 = p 2)
    (h3 : (f 7:ℤ) = m 7) (u3 : (a 3:ℤ) - b 3 = p 3)
    (h4 : (f 9:ℤ) = m 9) (u4 : (a 4:ℤ) - b 4 = p 4)
    (h5 : (f 11:ℤ) = m 11) (u5 : (a 5:ℤ) - b 5 = p 5)
    (h6 : (f 13:ℤ) = m 13) (u6 : (a 6:ℤ) - b 6 = p 6)
    (h7 : (f 15:ℤ) = m 15) (u7 : (a 7:ℤ) - b 7 = p 7)
    (h8 : (f 17:ℤ) = m 17) (u8 : (a 8:ℤ) - b 8 = p 8)
    (h9 : (f 19:ℤ) = m 19) (u9 : (a 9:ℤ) - b 9 = p 9) :
    (accum s a f:ℤ) - accum s b f =
      p 0 * g^18 * m 1 +
      p 1 * g^16 * m 3 +
      p 2 * g^14 * m 5 +
      p 3 * g^12 * m 7 +
      p 4 * g^10 * m 9 +
      p 5 * g^8 * m 11 +
      p 6 * g^6 * m 13 +
      p 7 * g^4 * m 15 +
      p 8 * g^2 * m 17 +
      p 9 * g^0 * m 19 := by
  simp only [accum,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hg,h0, ← u0, h1, ← u1, h2, ← u2, h3, ← u3, h4, ← u4, h5, ← u5, h6, ← u6, h7, ← u7, h8, ← u8, h9, ← u9]
  ring

def odd (a b : ℤ) (j : J) : ℕ → ℤ
  | 1 => mon1 a b j
  | 3 => mon3 a b j
  | 5 => mon5 a b j
  | 7 => mon7 a b j
  | 9 => mon9 a b j
  | 11 => mon11 a b j
  | 13 => mon13 a b j
  | 15 => mon15 a b j
  | 17 => mon17 a b j
  | 19 => mon19 a b j
  | _ => 0

theorem accum_eq {a b : ℕ} (ha : a ≤ 2^36) (hb : b ≤ 2^36) (j : J) (p : Power) :
    (accum gridN (main p) (digits a b j):ℤ) - accum gridN bias (digits a b j) =
      Core.numerator p a b j := by
  have hh := diff gridN grid (main p) bias (digits a b j) p.coeff (odd a b j)
    grid_eq
    (d1 ha hb j) (coeff_eq p 0) (d3 ha hb j) (coeff_eq p 1) (d5 ha hb j) (coeff_eq p 2) (d7 ha hb j) (coeff_eq p 3) (d9 ha hb j) (coeff_eq p 4) (d11 ha hb j) (coeff_eq p 5) (d13 ha hb j) (coeff_eq p 6) (d15 ha hb j) (coeff_eq p 7) (d17 ha hb j) (coeff_eq p 8) (d19 ha hb j) (coeff_eq p 9)
  rw [hh]
  simp only [numerator,plus,mix,odd,add_assoc]

def single (p : Power) (b : Box) (u s j : ℕ) :=
  let a := left' b s
  let c := left' b (s+1)
  let d := p.d * gridN^18 * digit a c 1 j
  let f := digits a c j
  Nat.ble ((accum gridN bias f <<< 40) + slot 64 u (20*s+j)*d)
    ((accum gridN (main p) f <<< 40) + (d <<< 35))

def extraTest (t : Item) :=
  allBelow (fun s => allBelow (single t.poly (basis t.d) t.u s) 20) 32

private theorem cmp {x y z d : ℕ} (h : (y <<< 40) + z*d ≤ (x <<< 40)+(d <<< 35)) :
    ((z:ℤ)-2^35)*d ≤ 2^40*((x:ℤ)-y) :=
  have he : (y:ℤ)*2^40 + z*(d:ℤ) ≤ (x:ℤ)*2^40 + d*2^35 := by
    simp only [Nat.shiftLeft_eq] at h
    exact_mod_cast h
  by linarith only [he]

theorem checked {t : Item} (hn : narrow (basis t.d)) (ht : extraTest t = true)
    (s : Segment) (j : J) :
    extraVal t.u (row s j) *
      ((t.poly.d:ℤ)*grid^18*mon1 (left (basis t.d) s) (right (basis t.d) s) j) ≤
        2^40*Core.numerator t.poly (left (basis t.d) s) (right (basis t.d) s) j :=
  have a := cut_size hn (n := s.val) (by omega)
  have b := cut_size hn (n := s.val+1) (by omega)
  have h := cmp (Nat.ble_eq.mp ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp ht s s.isLt) j j.isLt))
  by simpa only [Nat.cast_mul,Nat.cast_pow,accum_eq a b j,d1 a b j,grid_eq,
        cut_eq hn,left,right,extraVal,row] using! h

end T22.Price.Cal.Coeff
