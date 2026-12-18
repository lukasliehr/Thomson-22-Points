import T22.MomentPricing
import T22.MomentRecipe

/-! Rewrite the residual obligation against the small exact integer
columns. The charge function sees twenty Chebyshev slots per pair and
one exact tail instead of 99 stages of the odd series. -/
noncomputable section
namespace T22.Moment.Transform
open T22.Moment.Interval Endgame CAP
open scoped RealInnerProductSpace

def which (w : ℕ) (i j : Vertex) := slot 6 (slot 40 w (min i.val j.val +
  max i.val j.val*22)) 0

theorem lookup (w : ℕ) (i j : Vertex) :
    span w i j = (entry (which w i j)).box := rfl

def pair (k d : ℕ) (t : ℝ) :=
  let b := (entry k).box
  b.c * (block k).value (b.norm t) d / (block k).den

def total (w d : ℕ) (Y : Config) :=
  Rank.pairs fun i j => pair (which w i j) d ⟪Y i,Y j⟫

theorem exact_total (w d : ℕ) (hd : d < 20) (Y : Config) :
    totalPrice (span w) d Y = total w d Y :=
  congrArg Rank.pairs (funext fun i => funext fun j =>
    price_table ⟪Y i,Y j⟫ hd (which w i j))

def net {r : Row} (a : Prescription r) (blocks : List Block) (Y : Config) :=
  a.members.samples.avg fun k =>
    let Z := Y ∘ a.members.samples.order k
    total a.word a.degree Z - charge blocks Z

theorem net_eq {r : Row} (a : Prescription r) (h : a.degree < 20)
    (d : Prescription.Data) (Y : Config) :
    (a.sheet d).budget Y = net a d.blocks Y :=
  congrArg a.members.samples.avg (funext fun i =>
    congrArg (· - charge d.blocks (Y ∘ a.members.samples.order i))
      (exact_total _ _ h _))

end T22.Moment.Transform
