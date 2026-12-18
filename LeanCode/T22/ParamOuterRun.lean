import T22.ParamOuterInput

/-! Two 48-bit accumulators route the edge norms to opposite pairs.
Each packed score test processes all 640 scalar rows for one type key. -/
noncomputable section
namespace T22.Price.Chart.Nonedge.Input
open CAP CAP.Enum Rank Rank.Labels Replay
open Cal.Batch (Weights size mag column high)
open Lanes (Box add)

def square (f : Couplings) (i j : Label) (k : Fin 3) :=
  let x := slot 34 (f k) (ij i j)
  let v := Nat.add (Nat.sub x 8589934592) (Nat.sub 8589934592 x)
  Nat.mul v v

def normOK (f : Couplings) (w : ℕ) (i j : Label) : Bool :=
  Nat.ble (Nat.add (Nat.add (square f i j 0) (square f i j 1)) (square f i j 2))
    (Nat.mul (normAt w i j) (normAt w i j))

def frame (q : ℕ) (n : Input) (i j : Label) : Bool :=
  let x := n.atFst i j
  let y := n.atSnd i j
  Nat.blt x.val y.val && Strong.face q i j x && Strong.face q i j y && !(edge q x y) &&
    normOK n.a n.na i j && normOK n.b n.nb i j

def addr (n : Input) (i j : Label) := ij (n.atFst i j) (n.atSnd i j)

def route (q : ℕ) (n : Input) (w : ℕ) :=
  add fun i : Label => add fun j : Label =>
    if Nat.blt i.val j.val && edge q i j then
      Nat.shiftLeft (normAt w i j) (Nat.mul 48 (addr n i j))
    else 0

def cost (z : Weights) (b : Box) (I : Info) (A B s : ℕ) :=
  Nat.add (Nat.add (Nat.mul s (ones 64 640))
    (Nat.add (Nat.mul 1073741824 b.q) (add fun i => Nat.mul (mag (z i)) (column (z i) (b.p i)))))
    (Nat.add (Nat.mul A I.upper) (Nat.mul B I.lower))

def accepts (z : Weights) (d A B P N : ℕ) :=
  Nat.ble 4 d && Nat.blt d 49 &&
  frcN (size z) fun u =>
    frcN (Nat.add N (Nat.add (Nat.mul u 268435456) (Nat.mul (Nat.add A B) 536870911))) fun n =>
      let k := Nat.sub P n
      Nat.ble n P && Nat.blt (Nat.add (Nat.add k (Nat.mul u 536870912))
        (Nat.mul (Nat.add A B) 536870912)) (Nat.shiftLeft 1 64) &&
      Nat.beq (Nat.land (cost z (Cal.basis d) (info d) A B k) high) high

def stage (n : Input) (M : Weights) (i j : Label) (z : TypeKey) :=
  frcN z.index fun d =>
    accepts (fun t => slot 40 (M t) (i.val+23*j.val)) d (totalAt n.A i j) (totalAt n.B i j)
      (Quick.credit z) (Quick.debit n.base i j z)

def pair (q : ℕ) (n : Input) (M : Weights) (i j : Label) :=
  if edge q i j then frame q n i j else
    let c := Direct.Fast.count (Nat.land (Quick.neighbors q i) (Quick.neighbors q j))
    allBelow (fun k => stage n M i j ⟨false,c,k,false⟩) (c+1)

def valid (q : ℕ) (n : Input) : Bool :=
  Nat.blt q (Nat.shiftLeft 1 234) &&
  Nat.beq (route q n n.na) n.A && Nat.beq (route q n n.nb) n.B &&
  allPairs (fun i j => !(Nat.blt i.val j.val) || pair q n (matrix n.base) i j)

end T22.Price.Chart.Nonedge.Input
