import T22.PriceCalRange
import T22.PriceIncome
import T22.BillSpeedSound

/-! Reuse the packed star and one-sign subtraction for all calibrated
chord coefficients. All lookup keys remain explicit. -/
noncomputable section
namespace T22.Price.Cal.Light
open CAP CAP.Enum Rank Rank.Labels Replay
open Lanes (Order Box)
open Simple (seven neg width slot40 biasSum)

def price7 (a b c d e f g : ℕ) (box : Box) (s : ℕ) :=
  let shift := Nat.add s (Nat.mul 536870911 (seven (neg a) (neg b) (neg c) (neg d) (neg e) (neg f) (neg g)))
  let base := Nat.add (Nat.mul shift (ones 64 640)) (Nat.shiftLeft box.q 30)
  Nat.sub (Nat.add base (seven (Nat.mul a (box.p 0)) (Nat.mul b (box.p 1)) (Nat.mul c (box.p 2))
    (Nat.mul d (box.p 3)) (Nat.mul e (box.p 4)) (Nat.mul f (box.p 5)) (Nat.mul g (box.p 6)))) (biasSum box)

def accept (a b c d e f g u : ℕ) (box : Box) (data P N : ℕ) :=
  frcN (Nat.add N (Nat.add (Nat.shiftLeft u 28) 6755399441055744)) fun n =>
    let k := Nat.sub P n
    Nat.ble n P && Nat.blt (Nat.add (Nat.add k (Nat.shiftLeft u 29)) 13510798882111488)
      (Nat.shiftLeft 1 64) &&
    Nat.beq (Nat.land (Nat.add (price7 a b c d e f g box k) (Nat.mul 196608 data)) Batch.high) Batch.high

def near (q : ℕ) (i : Label) := Direct.Wide.neigh q i
def shared (q : ℕ) (i j : Label) := Direct.Fast.count (Nat.land (near q i) (near q j))
def chord (q : ℕ) (i j : Label) : Scalar.Kind :=
  ⟨(edge q i j).toNat, min (Speed.degree q i) (Speed.degree q j)-4,
    max (Speed.degree q i) (Speed.degree q j)-4, shared q i j⟩

def atKey (p : Payload) (i j : Label) (a b c d e f g u k : ℕ) (z : TypeKey) :=
  frcN z.index fun r =>
    present k r && accept a b c d e f g u (basis r) (extra k r) (Quick.credit z) (Quick.debit p i j z)

def test (q : ℕ) (p : Payload) (i j : Label) (a b c d e f g : ℕ) :=
  Batch.validKind (chord q i j) &&
  (frcN (chord q i j).key fun k =>
   frcN (width a b c d e f g) fun u =>
   Simple.compareWith q i j (atKey p i j a b c d e f g u k))

def fix (q : ℕ) (p : Payload) (a b c d e f g : ℕ) (i j : Label) : Bool :=
  !(Nat.blt i.val j.val) ||
    (frcN (slot40 a i j) fun A => frcN (slot40 b i j) fun B =>
     frcN (slot40 c i j) fun C => frcN (slot40 d i j) fun D =>
     frcN (slot40 e i j) fun E => frcN (slot40 f i j) fun F =>
     frcN (slot40 g i j) fun G => test q p i j A B C D E F G)

def allOK (q : ℕ) (p : Payload) :=
  let M := matrix p
  frcN (M 0) fun a => frcN (M 1) fun b => frcN (M 2) fun c =>
  frcN (M 3) fun d => frcN (M 4) fun e => frcN (M 5) fun f =>
  frcN (M 6) fun g => allPairs (fix q p a b c d e f g)

open T22.Packed.Fast (addUp diag)
def total (p : Payload) :=
  let w := addUp 22 fun i => addUp 22 (Speed.pairWord p i)
  let h := addUp 22 (slot 40 p.stars)
  Nat.blt (Nat.add (Nat.mul 18528753615 (2^56))
    (Nat.mul 100000000 (Nat.add (3*2^16*62913088177) (Nat.add (Nat.mul 484 (2^63))
      (Nat.mul (2^26) (22*2^39 + 5*p.A + 12*p.C + Lanes.add (fun k => diag (matrix p k))))))))
    (Nat.mul 100000000 (Nat.add w
      (Nat.mul (2^26) (h + 2*p.B + 7*22*34359738368))))

def all (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && total p && Speed.stars q p w && allOK q p

def each (e : Chunk.Entry) : Bool :=
  frcN (Census.weak.row e.1) fun g => all g e.2.2 e.2.1

end T22.Price.Cal.Light
