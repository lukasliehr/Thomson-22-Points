import CAP.Core.Packed

/-! C14. Packed trace, multiplier and pair-credit test for an angular leaf.
Factors have scale 2^15, angular weights scale 2^30 and pair credits 2^56.
The comparison uses 2^57 times the energy to avoid halving a face. -/
namespace T22.Strong
noncomputable section
open CAP

structure Leaf where
  factors : Nat
  lambda : Nat
  shares : Nat
  credits : Nat

def tot (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add s (f i))

def dist (x y : Nat) : Nat := Nat.add (Nat.sub x y) (Nat.sub y x)
def unpackF (L : Leaf) (k i : Nat) : Nat := slot 16 L.factors (Nat.add (Nat.mul k 22) i)
def unpackL (L : Leaf) (i : Nat) : Nat := slot 32 L.lambda i
def index (i j : Nat) : Nat := Nat.add (Nat.div (Nat.mul i (Nat.sub 43 i)) 2)
    (Nat.sub j (Nat.succ i))
def unpackC (L : Leaf) (i j : Nat) : Nat := slot 72 L.credits (index i j)

def normSq (L : Leaf) : Nat :=
  tot (fun k => tot (fun i => let x := dist (unpackF L k i) 32768; Nat.mul x x) 22) 61

def rawL (L : Leaf) : Nat := tot (unpackL L) 22
def absL (L : Leaf) : Nat := tot (fun i => dist (unpackL L i) 2147483648) 22

def rawC (L : Leaf) : Nat :=
  tot (fun i => tot (fun j => if Nat.blt i j then unpackC L i j else 2361183241434822606848) 22) 22

def valid (L : Leaf) : Bool :=
  let right := Nat.add (Nat.mul 2 (rawC L)) (Nat.mul (4*210828714) (22*2147483648))
  let left := Nat.add (Nat.add (Nat.mul (968*2361183241434822606848) 1)
    (Nat.mul 134217728 (normSq L)))
    (Nat.add (Nat.mul (4*210828714) (rawL L)) (Nat.mul 8 (absL L)))
  Nat.blt (Nat.add (Nat.mul 18528753615 144115188075855872) (Nat.mul 100000000 left))
    (Nat.mul 100000000 right)

inductive Tree where
  | leaf (w : Leaf)
  | cut (i j : Fin 22) (k : Nat) (left right : Tree)

def Tree.ok : Tree → Bool
  | .leaf L => valid L
  | .cut _ _ _ a b => a.ok && b.ok

end
end T22.Strong
