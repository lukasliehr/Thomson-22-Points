import T22.PriceChartTensor
import CAP.Core.Force
import CAP.Core.PackedLemmas

/-! Degree-five de Casteljau comparison. Every axis uses the fixed
address 36*a + 6*b + c, with a two's-complement offset of 2^63. -/
noncomputable section
namespace T22.Price.Chart.Tri
open CAP

def ofWord (x : ℕ) : Tensor ℤ :=
  fun a b c => (slot 64 x (36*a.val+6*b.val+c.val):ℤ) - 2^63

namespace Cut
def signBits := Nat.shiftLeft (ones 64 216) 63
def high (x : ℕ) := Nat.beq (Nat.land x signBits) signBits

def halves (x : ℕ) :=
  Nat.land (Nat.shiftRight x 1) (Nat.mul 9223372036854775807 (ones 64 216))

def mean (x y : ℕ) :=
  Nat.add (Nat.add (halves x) (halves y)) (Nat.land (Nat.land x y) (ones 64 216))

def step (s x : ℕ) := mean x (Nat.shiftRight x (Nat.mul 64 s))

def stripe (s r : ℕ) :=
  Nat.shiftLeft
    (Nat.mul (mask (Nat.mul 64 s)) (ones (Nat.mul 384 s) (Nat.div 36 s)))
    (Nat.mul (Nat.mul 64 s) r)

def gather (s a b c d e f : ℕ) :=
  Nat.lor (Nat.lor (Nat.lor (Nat.land a (stripe s 0)) (Nat.land b (stripe s 1)))
    (Nat.lor (Nat.land c (stripe s 2)) (Nat.land d (stripe s 3))))
    (Nat.lor (Nat.land e (stripe s 4)) (Nat.land f (stripe s 5)))

def left (s a b c d e f : ℕ) :=
  gather s a (Nat.shiftLeft b (Nat.mul 64 s)) (Nat.shiftLeft c (Nat.mul 128 s))
    (Nat.shiftLeft d (Nat.mul 192 s)) (Nat.shiftLeft e (Nat.mul 256 s))
    (Nat.shiftLeft f (Nat.mul 320 s))

def split (s x : ℕ) (test : ℕ → Bool) :=
  frcN (step s x) fun a =>
  frcN (step s a) fun b =>
  frcN (step s b) fun c =>
  frcN (step s c) fun d =>
  frcN (step s d) fun e =>
  test (left s x a b c d e) && test (gather s e d c b a x)

def next (s : ℕ) := if Nat.beq s 36 then 6 else if Nat.beq s 6 then 1 else 36

def descend : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ x => high x)
    (fun _ test s x => frcN x fun u => high u || split s u (test (next s)))
end Cut

def passes (x : ℕ) := Cut.descend 21 36 x

end T22.Price.Chart.Tri
