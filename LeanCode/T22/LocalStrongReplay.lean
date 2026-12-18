import T22.LocalStrongKernel
import T22.LocalStrongBridge

/-! Simultaneous comparison of all sixteen Bernstein coefficients on all
retained chord segments. A cut always passes the common endpoint to both
of its children. Table tags are verified once per graph. -/
namespace T22.Strong
open CAP Rank Rank.Labels Packed Packed.Fast
noncomputable section

abbrev Range := Label → Label → ℕ
def start : Range := fun _ _ => 0
def finish : Range := fun _ _ => 64
def setCut (p : Range) (i j : Label) (v : ℕ) : Range :=
  fun a b => if Nat.beq a.val i.val && Nat.beq b.val j.val then v else p a b

def tagAt (tags : ℕ) (i j : Label) := slot 4 tags (index i j)
def tagOk (q tags : ℕ) := allPairs fun i j =>
  !(Nat.blt i.val j.val) || Nat.beq (tagAt tags i j) (Bern.tag q i j)

inductive Hints where
 | leaf (data : ℕ)
 | cut (l r : Hints)

def edgeOK (L : Leaf) (tags hints : ℕ) (l u : Range)
    (g₁ g₂ g₃ g₄ g₅ g₆ g₇ : ℕ) (i j : Label) : Bool :=
  !(Nat.blt i.val j.val) || Nat.beq (tagAt tags i j) 0 ||
    let v := Nat.add i.val (Nat.mul 23 j.val)
    let h := slot 10 hints (index i j)
    let est := contribution 64 (Bern.cols 64 (tagAt tags i j))
      (slot 40 g₁ v) (slot 40 g₂ v) (slot 40 g₃ v) (slot 40 g₄ v) (slot 40 g₅ v)
      (slot 40 g₆ v) (slot 40 g₇ v) (l i j) (u i j) h
    frcN est fun z => Nat.blt z bad &&
      Nat.ble (Nat.add (unpackC L i j) 4611686035607257088)
        (Nat.add z 2361183241434822606848)

def leafOK (L : Leaf) (tags hints : ℕ) (l u : Range) : Bool :=
  let g := angular.G L.factors
  frcN (g 0) fun a => frcN (g 1) fun b => frcN (g 2) fun c =>
    frcN (g 3) fun d => frcN (g 4) fun e => frcN (g 5) fun f => frcN (g 6) fun g' =>
      allPairs (edgeOK L tags hints l u a b c d e f g')

def Tree.replay (tags : ℕ) : Tree → Hints → Range → Range → Bool
  | .leaf L, .leaf h, l, u => leafOK L tags h l u
  | .cut i j k a b, .cut x y, l, u =>
    a.replay tags x l (setCut u i j k) && b.replay tags y (setCut l i j k) u
  | _, _, _, _ => false

def Checked (q : ℕ) (t : Tree) : Prop :=
  ∃ tags hints, tagOk q tags = true ∧ t.replay tags hints start finish = true

end
end T22.Strong
