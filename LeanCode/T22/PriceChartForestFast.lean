import T22.PriceChartForest
import T22.PriceChartTileSound

/-! Endpoint intervals for the cut-forest checker, with the verified
broadcast in place of rebuilding each scalar array from its slots. -/
noncomputable section
namespace T22.Price.Chart.Forest
open Rank.Labels CAP CAP.Enum Batch Strong
open T22.Price.Chart.Affine (count)

def quickPrice (w : Bool) (A B C : Interval) (g : Tri.Weight) :=
  Rapid.small g && (frcN (Tile.tally w g) fun x =>
    frcN (pad w A B C x) fun y => Sparse.scan w g y 10 0 (count w))

def quickMode (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool) :=
  !free L j k w || !free L k i false || !free L i j false ||
    quickPrice w (slice L j k w false) (slice L k i false w) (slice L i j false w)
      (d.weight q i j k w)

def quickPair (q : ℕ) (L : Limits) (d : Detail) (j k : Vertex) :=
  if edge q j k then
    rangeOK L j k && (!Nat.blt j.val k.val || allV fun i =>
      !(face q i j k) ||
      ((!Nat.blt i.val j.val || quickMode q L d i j k false) &&
       (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
         quickMode q L d i j k true)))
  else true

def quick (q : ℕ) (L : Limits) (d : Detail) :=
  Nat.blt q (Nat.shiftLeft 1 234) && allPairs (quickPair q L d)

theorem quick_eq (q : ℕ) (L : Limits) (d : Detail) : quick q L d = accepts q L d :=
  have e : quickPair q L d = pair q L d := by
    funext i j
    simp only [quickPair,pair,quickMode,mode,quickPrice,price,Tile.amount_eq]
  by rw [quick,e,accepts]

def window (q : ℕ) (L : Limits) (d : Detail) (c n : ℕ) :=
  allBelow (fun t => allV (quickPair q L d (vertex (c+t)))) (n-c)

def Done (q : ℕ) (L : Limits) (d : Detail) (c n : ℕ) :=
  ∀ j, c ≤ j → j < n → allV (quickPair q L d (vertex j)) = true

variable {q : ℕ} {L : Limits} {d : Detail} {c m n : ℕ}

theorem prove (h : window q L d c n = true) : Done q L d c n :=
  fun j lo hi => have e := (allBelow_iff _ _).mp h (j-c) (by omega)
                 by rw [Nat.add_sub_of_le lo] at e; exact e

theorem join (a : Done q L d c m) (b : Done q L d m n) : Done q L d c n :=
  fun j lo hi => if e : j < m then a j lo e else b j (le_of_not_gt e) hi

theorem completed (hq : q < 2^234) (h : Done q L d 0 22) : accepts q L d = true :=
  (quick_eq _ _ _).symm.trans (Bool.and_eq_true_iff.mpr ⟨
    Nat.blt_eq.mpr (hq.trans_eq (Nat.one_shiftLeft 234).symm),
    (allBelow_iff _ _).mpr fun j hi => h j (Nat.zero_le _) hi⟩)

end T22.Price.Chart.Forest
#print axioms T22.Price.Chart.Forest.completed
