import T22.MomentSixFrame
import T22.RefSixMatrix

/-! Packed four-label inequalities. Subtract the 22 positive forms,
add an arbitrary multiple of the four-vector Gram determinant, and
lower bound the residual over the cube by the absolute coefficient sum. -/
noncomputable section
namespace T22.Moment.QuadCharge
open T22.Six

structure Witness where
  rank : ℤ
  sideMass : ℕ
  free : ℕ
  ends : List ℕ
  compound : List ℕ
  positions : List ℕ
  tensors : List ℕ

def lineCol (w i : ℕ) := spread 1 40 (CAP.slot 280 w i)
def quadCol (w i : ℕ) := spread 2 40 (CAP.slot 1120 w i)

def old (j : Fin 6) : Entry :=
  let y := Entry.variableAt params j
  if j = 5 then ((Entry.rat 69446 69805).times y).minus (Entry.rat 359 69805) else y

def endsWeight (j : Fin 6) := (Entry.integer 1).minus ((old j).power 2)
def cornerWeight (i : Fin 12) :=
  let q := old (Fin.ofNat 6 (i.val/2))
  if i.val%2 = 0 then (Entry.integer 1).minus q else (Entry.integer 1).plus q

def positive (w : Witness) : Entry :=
  let f := square 2 40 34 28 (quadCol w.free)
  let ends := Entry.sumF (fun j : Fin 6 => (endsWeight j).times
    (square 1 40 34 7 (lineCol (w.ends.getD j.val 0))))
  let cut := (Entry.rat w.sideMass (2^52)).times (side matrix)
  let c := cmpd matrix (fun j => lineCol (w.compound.getD j.val 0))
  let p := Entry.sumF (fun i : Fin 12 => (cornerWeight i).times
    (position matrix (fun j => lineCol (w.positions.getD (4*i.val+j.val) 0))))
  let t := Six.tensor matrix (fun j => lineCol (w.tensors.getD j.val 0))
  ((f.plus ends).plus cut).plus ((c.plus p).plus t)

def three (t : Terms) : Entry :=
  ((tri t.a 0 1 3).plus (tri t.b 0 2 4)).plus ((tri t.c 1 2 5).plus (tri t.d 3 4 5))

def loss (t : Terms) (w : Witness) : Entry :=
  (((Entry.rat w.rank (2^42)).times (det matrix)).minus (positive w)).minus (three t)

def approved (a : Entry) :=
  Digits.check params params.slots a &&
  decide (-(3:ℤ)*a.den ≤ 10000000 * Digits.score params.W params.slots a.num)

def Verified (p : Panel) : Prop := ∃ w : Witness, approved (loss p.terms w) = true

end T22.Moment.QuadCharge
