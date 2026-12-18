import T22.DirectBound
import T22.DirectBank
import T22.RankScreen

/-! Signed 22×21 factors and 231 interval indices. Evaluate the two
traces over the small positive factor and the revenue in the original
labelling. Every sum is on exact naturals with a removable offset. -/
noncomputable section
namespace T22.Rank.Direct
open CAP Fast Labels

def addr (i j : ℕ) := Nat.add i (Nat.shiftRight (Nat.mul j (Nat.sub j 1)) 1)

def price (r : Ticket) (i j : ℕ) :=
  frcN (pairType r.graph (vertex i) (vertex j)) fun k =>
  frcN (value r.factor i j) fun s =>
  frcN (slot 144 (Bank.select k) (slot 10 r.hint (addr i j))) fun m => Bank.bid s m

def prices (r : Ticket) :=
  addUp (fun j => addUp (fun i =>
    Bool.rec (motive := fun _ => ℕ) 0 (price r i j) (Nat.blt i j)) 22) 22

def diagonal (x : ℕ) := addUp (fun i => value x i i) 22
def charges :=
  Nat.add 3932068011008 (Nat.add (Nat.mul 231 Bank.offset)
    (Nat.add (Nat.shiftLeft (Nat.mul 22 Bin.biasZ) 14) (Nat.shiftLeft 22 37)))
def revenue (r : Ticket) :=
  Nat.add (prices r) (Nat.shiftLeft (diagonal r.factor) 14)

def target : ℕ := Nat.shiftLeft 22 24
def correction (a b d : ℕ) :=
  Nat.mul 3 (Nat.add (Nat.add (Nat.mul a a) (Nat.mul b b)) (Nat.mul 2 (Nat.mul d d)))

def enough (p a b d : ℕ) :=
  let h := Nat.sub target (Nat.add a b)
  Nat.ble (Nat.add a b) target &&
    Nat.blt (Nat.add (Nat.mul 6144 charges) (correction a b d))
      (Nat.add (Nat.mul 6144 p) (Nat.mul h h))

def test (r : Ticket) :=
  valid r.factor && enough (revenue r) (first r.factor 0) (first r.factor 1) (cross r.factor)

def charged (r : Ticket) (i j : Label) :=
  ((price r i j : ℝ) - Bank.offset) / 2^38

end T22.Rank.Direct
