import T22.PriceRun

/-! Compare all interval prices without allocating a Fin index for every term. -/
noncomputable section
namespace T22.Price.Simple
open CAP CAP.Enum Rank Rank.Labels Replay
open Quick (mag column high bias credit debit)
open Lanes (Order Box)

def seven (a b c d e f g : ℕ) :=
  Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) (Nat.add (Nat.add e f) g)

def inc (x w : ℕ) :=
  Nat.mul (Nat.add (Nat.sub x 34359738368) (Nat.sub 34359738368 x))
    (Bool.rec (motive := fun _ => ℕ) w (Nat.sub (Nat.mul 536870911 (ones 64 512)) w)
      (Nat.blt x 34359738368))

def total (a b c d e f g : ℕ) (box : Box) (s : ℕ) :=
  Nat.add (Nat.mul s (ones 64 512)) (Nat.add (Nat.shiftLeft box.q 30)
    (seven (inc a (box.p 0)) (inc b (box.p 1)) (inc c (box.p 2))
      (inc d (box.p 3)) (inc e (box.p 4)) (inc f (box.p 5)) (inc g (box.p 6))))

def width (a b c d e f g : ℕ) :=
  Nat.add 1073741824 (seven (mag a) (mag b) (mag c) (mag d) (mag e) (mag f) (mag g))

def neg (x : ℕ) := Nat.sub 34359738368 x
def biasSum (box : Box) := Nat.shiftLeft
  (seven (box.p 0) (box.p 1) (box.p 2) (box.p 3) (box.p 4) (box.p 5) (box.p 6)) 35

def price7 (a b c d e f g : ℕ) (box : Box) (s : ℕ) :=
  let shift := Nat.add s (Nat.mul 536870911 (seven (neg a) (neg b) (neg c) (neg d) (neg e) (neg f) (neg g)))
  let base := Nat.add (Nat.mul shift (ones 64 512)) (Nat.shiftLeft box.q 30)
  Nat.sub (Nat.add base (seven (Nat.mul a (box.p 0)) (Nat.mul b (box.p 1)) (Nat.mul c (box.p 2))
    (Nat.mul d (box.p 3)) (Nat.mul e (box.p 4)) (Nat.mul f (box.p 5)) (Nat.mul g (box.p 6)))) (biasSum box)

def accept (a b c d e f g u : ℕ) (box : Box) (P N : ℕ) :=
  frcN (Nat.add N (Nat.shiftLeft u 28)) fun n =>
    let k := Nat.sub P n
    Nat.ble n P && Nat.blt (Nat.add k (Nat.shiftLeft u 29)) (Nat.shiftLeft 1 64) &&
    Nat.beq (Nat.land (price7 a b c d e f g box k) high) high

def test (q : ℕ) (p : Payload) (i j : Label) (a b c d e f g : ℕ) :=
  frcN (width a b c d e f g) fun u =>
  let op := fun z : TypeKey =>
    accept a b c d e f g u (Lanes.shared z.index) (credit z) (debit p i j z)
  if edge q i j then
    allBelow (fun h => op ⟨true,2,h,false⟩) 3 &&
      (Nat.beq (Direct.Fast.count (Quick.neighbors q i)) 4 ||
       Nat.beq (Direct.Fast.count (Quick.neighbors q j)) 4 || op ⟨true,2,0,true⟩)
  else
    let n := Direct.Fast.count (Nat.land (Quick.neighbors q i) (Quick.neighbors q j))
    allBelow (fun h => op ⟨false,n,h,false⟩) (n+1)

def slot40 (M : ℕ) (i j : Label) :=
  Nat.land (Nat.shiftRight M (Nat.mul 40 (Nat.add i.val (Nat.mul 23 j.val)))) 1099511627775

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
end T22.Price.Simple
