import T22.ParamDef
import T22.ParamData
import CAP.Interval.TermSound

/-! Bridge from the 140-instruction straight-line program to the spectrum formula. -/
noncomputable section
namespace T22.Param
open CAP.Interval

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Tm in
def expression : Tm :=
  let s := var 0
  let z := nat 0
  let o := nat 1
  let t := nat 2
  let k := nat 3
  let s2 := mul s s
  let u := inv (sqrt (add t s2))
  let v := inv (sqrt k)
  let u2 := mul u u
  let w := mul s u
  let neg := sub z
  let f := fun (n : ℕ) (x : Tm) => mul (nat n) (inv (sqrt (sub t (mul t x))))
  let p := add (f 3 (neg o)) (f 12 z)
  let p := add p (f 6 (mul (neg o) (inv k)))
  let p := add p (f 12 v)
  let p := add p (f 12 (neg v))
  let p := add p (f 24 u)
  let p := add p (f 24 (neg u))
  let p := add p (f 12 w)
  let p := add p (f 12 (neg w))
  let p := add p (f 12 (mul (mul (neg (add t s)) u) v))
  let p := add p (f 12 (mul (mul (sub t s) u) v))
  let p := add p (f 24 (mul w v))
  let p := add p (f 6 (mul (sub s2 t) u2))
  let p := add p (f 12 (mul (neg s2) u2))
  let p := add p (f 12 (mul (add o (mul t s)) u2))
  let p := add p (f 12 (mul (sub o (mul t s)) u2))
  add p (f 24 (neg u2))

theorem agreement : agrees prog 1 expression out = true := by decide +kernel

def raw (s : ℝ) : ℝ :=
  let c := fun n : ℕ => (n : ℝ)
  let u := (Real.sqrt (c 2 + s * s))⁻¹
  let v := (Real.sqrt (c 3))⁻¹
  let f := fun t : ℝ => (Real.sqrt (c 2 - c 2 * t))⁻¹
  c 3 * f (c 0 - c 1) + c 12 * f (c 0) + c 6 * f ((c 0 - c 1) * (c 3)⁻¹) +
  c 12 * f v + c 12 * f (c 0 - v) +
  c 24 * f u + c 24 * f (c 0 - u) + c 12 * f (s * u) + c 12 * f (c 0 - s * u) +
  c 12 * f ((c 0 - (c 2 + s)) * u * v) + c 12 * f ((c 2 - s) * u * v) + c 24 * f (s * u * v) +
  c 6 * f ((s * s - c 2) * (u * u)) + c 12 * f ((c 0 - s * s) * (u * u)) +
  c 12 * f ((c 1 + c 2 * s) * (u * u)) + c 12 * f ((c 1 - c 2 * s) * (u * u)) + c 24 * f (c 0 - (u * u))

theorem raw_eq (s : ℝ) : (sem cfg prog [s]).getD out 0 = raw s :=
  (agrees_sound cfg prog [s] expression out agreement).trans (show expression.eval cfg [s] = raw s from rfl)

theorem sem_eq (s : ℝ) : (sem cfg prog [s]).getD out 0 = reduced s := by
  simp only [raw_eq, raw, reduced, pow_two, div_eq_mul_inv, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub]
end T22.Param
