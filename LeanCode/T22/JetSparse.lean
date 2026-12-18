import T22.JetPick

/-! Route sparse exceptions directly to their lane and then recover
the original grouped conditional check for the same graph and cell. -/
noncomputable section
namespace T22.Price.Chart.Forest.JetSparse
open CAP CAP.Enum Batch Strong Rank.Labels Finset
open Tri (Weight Vec)
open Batch.JetPick (Imp)
open T22.Price.Chart.Affine (count)
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option Elab.async false

def guarded (w : Bool) (A B C : Interval) (g : Weight) (x y z : ℕ) :=
  Rapid.small g && frcN (Jet.board w g x y z) fun v =>
    frcN (pad w A B C v) fun u => JetPick.seek w g x y z (count w) u

def attempt (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool) (x y z : ℕ) :=
  !free L j k w || !free L k i false || !free L i j false ||
    guarded w (slice L j k w false) (slice L k i false w) (slice L i j false w)
      (Jet.weight d i j k w) x y z

def group (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :=
  let A := Jet.weight d i j k false
  let a := Nat.beq (Speed.degree q i) 4
  let b := Nat.beq (Speed.degree q j) 4
  let c := Nat.beq (Speed.degree q k) 4
  frcN (Rapid.scalarN A.a) fun x =>
    frcN (Rapid.scalarN A.b) fun y =>
      frcN (Rapid.scalarN A.c) fun z =>
        attempt L d i j k false x y z &&
        (b || c || attempt L d i j k true x y z) &&
        (a || c || attempt L d j i k true y x z) &&
        (a || b || attempt L d k i j true z x y)

def here (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :=
  !Nat.blt j.val k.val || group q L d i j k

def grouped (q : ℕ) (L : Limits) (d : Detail) (i j : Vertex) :=
  if edge q i j then
    rangeOK L i j && (!Nat.blt i.val j.val ||
      (Nat.beq (Fast.hits q i j) 2 && here q L d i j (d.input.atFst i j) &&
        here q L d i j (d.input.atSnd i j)))
  else true

def test (q : ℕ) (L : Limits) (d : Detail) (a b : ℕ) :=
  allBelow (fun t => allV (grouped q L d (vertex (a+t)))) (b-a)


theorem guarded_ok (w : Bool) (A B C : Interval) (g : Weight) (x y z : ℕ) :
    Imp (guarded w A B C g x y z) (JetGrid.guarded w A B C g x y z) :=
  JetPick.both (JetPick.identity (Rapid.small g)) <|
    JetPick.force (a := Jet.board w g x y z)
      (f := fun v => frcN (pad w A B C v) (JetPick.seek w g x y z (count w)))
      (k := fun v => frcN (pad w A B C v)
        (fun u => Focus.seek w g x y z u 10 0 (count w))) fun _ =>
      JetPick.force (f := JetPick.seek w g x y z (count w))
        (k := fun u => Focus.seek w g x y z u 10 0 (count w))
        (fun _ => JetPick.restore)

theorem attempt_ok (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool) (x y z : ℕ) :
    Imp (attempt L d i j k w x y z) (JetGrid.attempt L d i j k w x y z) :=
  JetPick.any (guarded_ok w (slice L j k w false) (slice L k i false w) (slice L i j false w)
    (Jet.weight d i j k w) x y z)

theorem group_ok (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :
    Imp (group q L d i j k) (JetGrid.group q L d i j k) := by
  unfold group JetGrid.group
  refine JetPick.force fun x => JetPick.force fun y => JetPick.force fun z => ?_
  exact JetPick.both
    (JetPick.both
      (JetPick.both (attempt_ok L d i j k false x y z) (JetPick.any (attempt_ok L d i j k true x y z)))
      (JetPick.any (attempt_ok L d j i k true y x z)))
    (JetPick.any (attempt_ok L d k i j true z x y))

theorem here_ok (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :
    Imp (here q L d i j k) (JetGrid.here q L d i j k) :=
  JetPick.any (group_ok q L d i j k)

theorem grouped_ok (q : ℕ) (L : Limits) (d : Detail) (i j : Vertex) :
    Imp (grouped q L d i j) (JetGrid.grouped q L d i j) := by
  unfold grouped JetGrid.grouped
  split
  · exact JetPick.both (JetPick.identity _) (JetPick.any (JetPick.both
      (JetPick.both (JetPick.identity _) (here_ok q L d i j (d.input.atFst i j)))
      (here_ok q L d i j (d.input.atSnd i j))))
  · exact JetPick.identity _

theorem prove {q a b : ℕ} {L : Limits} {d : Detail} (e : test q L d a b = true) :
    JetGrid.Passed q L d a b :=
  fun j h t =>
    have g := (allBelow_iff _ _).mp e (j-a) (by omega)
    have u : allV (grouped q L d (vertex j)) = true :=
      by simpa only [Nat.add_sub_of_le h] using g
    Group.allv fun k => grouped_ok q L d (vertex j) k (allV_sound u k)

end T22.Price.Chart.Forest.JetSparse
#print axioms T22.Price.Chart.Forest.JetSparse.prove
