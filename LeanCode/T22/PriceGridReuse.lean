import T22.ParamSparseReuse
import T22.ParamForestFocus
import T22.ParamForestProof

/-! Reuse the three scalar price arrays within each restricted face,
including every exceptional tensor of that face. -/
noncomputable section
namespace T22.Price.Chart.Forest.Group
open CAP CAP.Enum Batch Strong Rank.Labels
open Tri (Weight Vec)
open T22.Price.Chart.Affine (count)
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

def guarded (w : Bool) (A B C : Interval) (g : Weight) (x y z : ℕ) :=
  Rapid.small g && frcN (Reuse.board w g x y z) fun v =>
    frcN (pad w A B C v) fun u => Focus.seek w g x y z u 10 0 (count w)

def attempt (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool) (x y z : ℕ) :=
  !free L j k w || !free L k i false || !free L i j false ||
    guarded w (slice L j k w false) (slice L k i false w) (slice L i j false w)
      (d.weight q i j k w) x y z

def group (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :=
  let A := d.weight q i j k false
  let a := Nat.beq (Speed.degree q i) 4
  let b := Nat.beq (Speed.degree q j) 4
  let c := Nat.beq (Speed.degree q k) 4
  frcN (Rapid.scalarN A.a) fun x =>
    frcN (Rapid.scalarN A.b) fun y =>
      frcN (Rapid.scalarN A.c) fun z =>
        attempt q L d i j k false x y z &&
        (b || c || attempt q L d i j k true x y z) &&
        (a || c || attempt q L d j i k true y x z) &&
        (a || b || attempt q L d k i j true z x y)

def grouped (q : ℕ) (L : Limits) (d : Detail) (i j : Vertex) :=
  if edge q i j then
    rangeOK L i j && (!Nat.blt i.val j.val || allV fun k =>
      !Nat.blt j.val k.val || !face q i j k || group q L d i j k)
  else true

def test (q : ℕ) (L : Limits) (d : Detail) (a b : ℕ) :=
  allBelow (fun t => allV (grouped q L d (vertex (a+t)))) (b-a)

theorem fee_eq (w : Bool) (A B C : Interval) (g : Weight) :
    guarded w A B C g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) =
      price w A B C g := by
  have eq : Reuse.board w g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) =
      tally w g := by
    rw [← Rapid.amount_eq,← Tile.amount_eq]
    have h {α : Type} (n : ℕ) (f : ℕ → α) : frcN n f = f n := rfl
    simp only [Reuse.board,Reuse.line,Tile.tally,Tile.prices,h]
  unfold guarded
  rw [eq]
  have h {α : Type} (n : ℕ) (f : ℕ → α) : frcN n f = f n := rfl
  apply Focus.and_eq_of
  intro hp
  simp only [h,Rapid.amount_eq,Focus.seek_eq (Rapid.small_ok hp)]

theorem attempt_eq (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool)
    (a b c : Vec) (ha : (d.weight q i j k w).a = a) (hb : (d.weight q i j k w).b = b)
    (hc : (d.weight q i j k w).c = c) :
    attempt q L d i j k w (Rapid.scalarN a) (Rapid.scalarN b) (Rapid.scalarN c) =
    mode q L d i j k w := by
  subst a b c
  rw [attempt,fee_eq,mode]

end T22.Price.Chart.Forest.Group
