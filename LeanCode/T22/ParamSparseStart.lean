import T22.ParamSparse

/-! Select the two opposite labels directly. The graph comparison also
checks that the two supplied labels exhaust the common neighbors. -/
noncomputable section
namespace T22.Price.Chart.Batch.Fast
open CAP CAP.Enum Rank.Labels Strong Replay
open Tri (Weight)
abbrev Test := Bool → Weight → Bool

def sign (d : Detail) (i j k : Vertex) : ℤ :=
  if k = d.input.atFst i j then -1 else 1

def oriented (d : Detail) (i j k : Vertex) (a r : Bool) : Part :=
  let p := record d.input.base
  let s := sign d i j k
  ⟨0 - p.minPair i j - 2^26 * ((if a then p.arc i j + p.arc j i else 0) +
      2 * (if r then p.loss i j else 0)) +
    s * (d.adjust i j + if a then 2^26 * d.share i j 0 else 0),
    Detail.coord_vec (get (matrix d.input.base) i j) s (d.share i j),
    link d.input i j k,if a then d.β i j else 0⟩

def part (d : Detail) (i j k : Vertex) (a r : Bool) :=
  if i < j then oriented d i j k a r else (oriented d j i k a r).reverse

def weight (d : Detail) (i j k : Vertex) (w : Bool) :=
  (part d j k i w false).merge (part d k i j false w) (part d i j k false w)
    (d.α i) (d.α j) (d.α k)

def examine (test : Test) (q : ℕ) (d : Detail) (i j k : Vertex) :=
  (!Nat.blt i.val j.val || test false (weight d i j k false)) &&
    (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
      test true (weight d i j k true))

def hits (q : ℕ) (i j : Vertex) :=
  Rank.Direct.Fast.count (Nat.land (Quick.neighbors q i) (Quick.neighbors q j))

def rig (test : Test) (q : ℕ) (d : Detail) (j k : Vertex) :=
  if Nat.blt j.val k.val && edge q j k then
    Nat.beq (hits q j k) 2 && examine test q d (d.input.atFst j k) j k &&
      examine test q d (d.input.atSnd j k) j k
  else true

end T22.Price.Chart.Batch.Fast
