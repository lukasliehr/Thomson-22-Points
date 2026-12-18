import T22.MomentCubeKernel
import CAP.Enum.ListSound

/-! A compact certificate for contact-face polynomials. The 15-bit
labels are independent hints, checked against every increasing triple.
Each prefix tree uses 0 for a leaf and 1,2,3 for the three split axes. -/
namespace T22.Strong.Surface
noncomputable section
open Rank Rank.Labels CAP CAP.Enum

abbrev Branch := CAP.Bernstein.Tree
def pick (s : ℕ) (r : ℕ) (d : ℕ) : Label := vertex (slot 5 s (3*r + d))

def covers (q s : ℕ) : Bool :=
  allBelow (fun k => allBelow (fun j => allBelow (fun i =>
    !(face q (vertex i) (vertex j) (vertex k)) ||
       !(allBelow (fun r => !(Nat.beq (pick s r 0) i && Nat.beq (pick s r 1) j &&
         Nat.beq (pick s r 2) k)) 40)) j) k) 22

/-- A tree is decoded within a bounded depth. Results of decoding,
including the bounds and fallback case, face the original Bernstein test. -/
def decode : ℕ → ℕ → Branch × ℕ
  | 0, h => (.leaf,h)
  | n+1, h =>
    let op := Nat.land 3 h
    let u := Nat.shiftRight h 2
    if Nat.beq op 0 then (.leaf,u)
    else
      let a := decode n u
      let b := decode n a.2
      (.split (Nat.sub op 1) a.1 b.1,b.2)

def checked (q s : ℕ) (L : Leaf) (r : ℕ) (code : ℕ) :=
  Moment.Cube.check L q (pick s r 0) (pick s r 1) (pick s r 2) (decode 64 code).1

def Tested (q s : ℕ) (L : Leaf) (r : ℕ) : Prop := ∃ code, checked q s L r code = true
def Complete (q s : ℕ) (L : Leaf) := ∀ r : ℕ, r < 40 → Tested q s L r

def listing : Strong.Tree → List Leaf
  | .leaf x => [x]
  | .cut _ _ _ a b => listing a ++ listing b

def get (t : Strong.Tree) (r : ℕ) : Leaf := (listing t).getD r ⟨0,0,0,0⟩

def Span (q s : ℕ) (t : Strong.Tree) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → Complete q s (get t k)

theorem Span.join {q s i n m : ℕ} {t : Strong.Tree}
    (a : Span q s t i n) (b : Span q s t (i+n) m) : Span q s t i (n+m) :=
  fun k h₁ h₂ => if he : k < i+n then a k h₁ he else b k (by omega) (by omega)

end
end T22.Strong.Surface
