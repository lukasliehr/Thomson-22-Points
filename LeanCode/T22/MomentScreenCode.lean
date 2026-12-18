import T22.SplitLookup18
import CAP.Core.PackedLemmas

/-! Test 128 order-eighteen graphs per integer operation. Each
graph occupies its original 153-bit slot. Only the bottom seven
bits of each slot are needed for the degree counts. -/
noncomputable section
namespace T22.Split.Filter18
open Layers CAP

def listSum (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i z => Nat.add z (f i))

def grid := ones 153 128

def raw (k : ℕ) := Nat.shiftRight (pick18_1 (128*k)) (19584*(k%2))

def plane (q p : ℕ) := Nat.land (Nat.shiftRight q p) grid

def addr (u v : ℕ) := 233 - (u+v*(v-1)/2)

def above (q u v : ℕ) :=
  let p := addr u v
  if Nat.ble 81 p then plane q (p-81) else 0

def entry (q u v : ℕ) :=
  if Nat.blt u v then above q u v else if Nat.blt v u then above q v u else 0

def degree (q u : ℕ) := listSum (entry q u) 22

def ge (a z : ℕ) := plane (Nat.add z (Nat.mul (64-a) grid)) 6

def mark (q a : ℕ) := listSum (fun i => ge a (degree q i)) 22

def incidences (q a : ℕ) := Nat.sub (mark q a) (mark q (a+1))

def survivors (q : ℕ) :=
  let good := Nat.sub grid (ge 1 (mark q 8))
  Nat.land good (Nat.sub grid (ge 6 (incidences q 4)))

def exceptions (q : ℕ) :=
  let good := Nat.sub grid (ge 1 (mark q 8))
  let f := incidences q 4
  let s := incidences q 7
  Nat.land (Nat.land good (ge 6 f)) (Nat.sub grid (ge 8 (Nat.add f s)))

def thin (x : ℕ) := Nat.mod x (2^152-1)
def count (x : ℕ) := Nat.mod x (2^153-1)
def live (k : ℕ) := min 128 (399540-128*k)

def crop (k x : ℕ) := x &&& mask (153*live k)
def filter (k : ℕ) := crop k (survivors (raw k))
def rescue (k : ℕ) := crop k (exceptions (raw k))

def check (k bits more c : ℕ) :=
  Nat.beq (thin (filter k)) bits && Nat.beq (thin (rescue k)) more && Nat.beq (count (filter k)) c

end T22.Split.Filter18
