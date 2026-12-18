import T22.RankSpan
import T22.RefStrongAngular
import T22.MomentSigns
import T22.MomentAdjust

/-! The additional determinant is normalized by 1-h². A face has one
reserved family of squares at the next block index. -/
noncomputable section
namespace T22.Labelled.Seal
open Kronecker Entry MvPolynomial Factory
open Moment.QuadCharge

namespace Case

def tilt (u : Entry) := ((rat 1000000 332511).times u).minus (rat 667489 332511)

def bent (g : Case) (i j k : Label) : Entry :=
  let u := tilt (Seal.product (tag g.q i j) 0)
  let v := tilt (Seal.product (tag g.q i k) 1)
  let w := tilt (Seal.product (tag g.q j k) 2)
  (Kronecker.det u v w).times (g.sq (lookup g.squareIndex i j k.val+8) 7)

def solidTest (g : Case) (i j k : Label) : Bool :=
  let a := (g.difference i j k).plus (pack3 (adjust i j k))
  let t := if Strong.face g.q i j k then
    (a.plus (g.supplement Moment.Solid.signs i j k)).minus (g.bent i j k) else a
  triTest t (g.led.net i.val j.val k.val)

end Case

def stage3 (g : Case) (i j : ℕ) :=
  Rank.Scalar.span (fun k => g.solidTest (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k) = true) (j+1) (21-j)
def stage2 (g : Case) (i : ℕ) := Rank.Scalar.span (stage3 g i) (i+1) (20-i)
def solidChecked (g : Case) := Rank.Scalar.span (stage2 g) 0 20

theorem stage_ok {g : Case} (h : solidChecked g) (i j k : Label)
    (hi : i < j) (hj : j < k) : g.solidTest i j k = true :=
  have h₀ : i.val < j.val := hi
  have h₀' : j.val < k.val := hj
  have h₀'' : k.val < 22 := k.isLt
  have h₁ := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have h₂ := Rank.Scalar.span.get (i := j.val) h₁ (by omega) (by omega)
  have h₃ := Rank.Scalar.span.get (i := k.val) h₂ (by omega) (by omega)
  by simpa only [Fin.ofNat,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt k.isLt] using! h₃

end T22.Labelled.Seal
