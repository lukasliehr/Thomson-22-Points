import T22.RankSolidBridge
import T22.RankMarkedTriple
import T22.LocalRimKernel
import T22.LocalRimAllowed
import T22.MomentMarkedAdjust
import CAP.Enum.ListSound

/-! A triple has either a direct signed comparison or no active term.
On a face check all allowed choices of the weak diagonal. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory
open CAP.Enum
open Moment.MarkCharge

variable (g : Marked)

def bent (i j k : Label) : Entry :=
  let u := Case.tilt (product g.layout g.word i j 0)
  let v := Case.tilt (product g.layout g.word i k 1)
  let w := Case.tilt (product g.layout g.word j k 2)
  (Kronecker.det u v w).times (g.sq (lookup g.squareIndex i j k.val+8) 7)

def credit (i j k : Label) := g.led.rawTriple i j k / 10^30

def pay (a : Entry) (c : ℕ) : Bool :=
  Digits.check g.layout g.layout.slots a &&
    decide (((c:ℤ)-2^127)*a.den ≤ 10^30 * Digits.score g.layout.W g.layout.slots a.num)

def nullIndex (i j : Label) : Bool :=
  allBelow (fun r => allBelow (fun s => Nat.beq (g.index i j r s) 0)
    (g.count i j r)) g.orders

def nullAt (i j k : Label) := g.nullIndex i j || g.nullIndex i k

def empty : Bool :=
  allBelow (fun v => (Seal.entry (load g.rows 0) v == 0)) 106

variable (b : Bank) (E : Extra)

def first (i j k : Label) :=
  (g.difference i j k).plus (pack3 g.layout (adjust b i j k))

def wzero (i j k : Label) : Bool :=
  Nat.beq (weakAdjust b i j k 0) 0 &&
    (Nat.beq (weakAdjust b i j k 1) 0 && Nat.beq (weakAdjust b i j k 2) 0)

def free (i j k : Label) : Bool :=
  Nat.beq (adjust b i j k) 0 &&
  (Nat.ble (g.led.net i.val j.val k.val) (2^127) &&
  (Nat.beq (g.shareWord i j k) 0 &&
  (Nat.beq (g.shareWord i k j) 0 &&
  (Nat.beq (g.shareWord j k i) 0 &&
  (g.nullAt i j k && (g.nullAt j i k && g.nullAt k i j))))))

def weakTerm (i j k : Label) : Option (Fin 3) → Entry
  | none => integer 0
  | some p => pack3 g.layout (weakAdjust b i j k p)

def tested (i j k : Label) (p : Option (Fin 3)) : Bool :=
  !allowed g.word i j k p ||
  g.pay ((((g.first b i j k).minus (g.bent i j k)).plus
      (g.weakTerm b i j k p)).plus (E.pack g.layout g.q g.word i j k p))
    (g.led.net i.val j.val k.val)

def pass (i j k : Label) : Bool :=
  if Strong.face g.q i j k then
    g.tested b E i j k none &&
     (g.tested b E i j k (some 0) &&
      (g.tested b E i j k (some 1) && g.tested b E i j k (some 2)))
  else wzero b i j k && (g.free b i j k ||
    g.pay (g.first b i j k) (g.led.net i.val j.val k.val))

end T22.Labelled.Seal.Marked
