import T22.ParamSparseTile
import T22.PriceChartForestFast

/-! Preserve the affine pretest and cut padding. Only the boxes with a
missing guard bit need the full three-axis price calculation. -/
noncomputable section
namespace T22.Price.Chart.Forest
open CAP CAP.Enum Rank.Labels Batch Strong
open Tri (Weight)

def focusPrice (w : Bool) (A B C : Interval) (g : Weight) :=
  Rapid.small g && (frcN (Tile.tally w g) fun x =>
    frcN (pad w A B C x) (Focus.scan w g))

def focusMode (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool) :=
  !free L j k w || !free L k i false || !free L i j false ||
    focusPrice w (slice L j k w false) (slice L k i false w) (slice L i j false w)
      (d.weight q i j k w)

def focusPair (q : ℕ) (L : Limits) (d : Detail) (j k : Vertex) :=
  if edge q j k then
    rangeOK L j k && (!Nat.blt j.val k.val || allV fun i =>
      !(face q i j k) ||
      ((!Nat.blt i.val j.val || focusMode q L d i j k false) &&
       (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
         focusMode q L d i j k true)))
  else true

theorem and_eq_of {k u v : Bool} (h : k = true → u = v) : (k && u) = (k && v) := by
  cases k
  · rfl
  · rw [h rfl]

theorem focusPrice_eq (w : Bool) (A B C : Interval) (g : Weight) :
    focusPrice w A B C g = quickPrice w A B C g :=
  and_eq_of (fun h => congrArg
    (fun f : ℕ → Bool => frcN (Tile.tally w g) fun x => frcN (pad w A B C x) f)
    (funext (Focus.scan_eq (w := w) (Rapid.small_ok h))))

theorem focusPair_eq (q : ℕ) (L : Limits) (d : Detail) :
    focusPair q L d = quickPair q L d := by
  funext i j
  simp only [focusPair,quickPair,focusMode,quickMode,focusPrice_eq]

def focusWindow (q : ℕ) (L : Limits) (d : Detail) (c n : ℕ) :=
  allBelow (fun t => allV (focusPair q L d (vertex (c+t)))) (n-c)

theorem focused {q : ℕ} {L : Limits} {d : Detail} {c n : ℕ}
    (h : focusWindow q L d c n = true) : Done q L d c n :=
  prove (by rw [window,← focusPair_eq]; exact h)

end T22.Price.Chart.Forest
#print axioms T22.Price.Chart.Forest.focused
