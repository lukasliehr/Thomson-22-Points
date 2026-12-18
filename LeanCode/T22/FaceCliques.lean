import T22.FaceBase
import CAP.Enum.ListSound

/-!
The lists are untrusted proposals. Exhaustiveness is checked below with
CAP.Enum and a finite search over all labelled complete subgraphs.
-/

noncomputable section
open CAP.Enum
namespace T22.Face

abbrev Pair := Label × Label
abbrev Triple := Label × Label × Label

def pairFin (p : Pair) : Finset Label := {p.1, p.2}
def triFin (t : Triple) : Finset Label := {t.1, t.2.1, t.2.2}

def pairs : List Pair :=
  [(0, 2),
   (0, 5),
   (0, 12),
   (0, 13),
   (0, 15),
   (0, 19),
   (1, 3),
   (1, 14),
   (1, 17),
   (1, 20),
   (1, 21),
   (2, 5),
   (2, 10),
   (2, 11),
   (2, 12),
   (3, 4),
   (3, 8),
   (3, 14),
   (3, 16),
   (3, 20),
   (4, 7),
   (4, 8),
   (4, 16),
   (4, 18),
   (5, 7),
   (5, 11),
   (5, 15),
   (5, 18),
   (6, 8),
   (6, 9),
   (6, 13),
   (6, 14),
   (6, 19),
   (6, 21),
   (7, 8),
   (7, 9),
   (7, 15),
   (7, 18),
   (8, 9),
   (8, 14),
   (9, 15),
   (9, 19),
   (10, 11),
   (10, 12),
   (10, 17),
   (10, 20),
   (11, 16),
   (11, 18),
   (11, 20),
   (12, 13),
   (12, 17),
   (13, 17),
   (13, 19),
   (13, 21),
   (14, 21),
   (15, 19),
   (16, 18),
   (16, 20),
   (17, 20),
   (17, 21)]

def triples : List Triple :=
  [(0, 2, 5),
   (2, 0, 12),
   (0, 5, 15),
   (12, 0, 13),
   (13, 0, 19),
   (0, 15, 19),
   (3, 1, 14),
   (1, 3, 20),
   (14, 1, 21),
   (17, 1, 20),
   (1, 17, 21),
   (5, 2, 11),
   (2, 10, 11),
   (10, 2, 12),
   (4, 3, 8),
   (3, 4, 16),
   (8, 3, 14),
   (3, 16, 20),
   (7, 4, 8),
   (4, 7, 18),
   (16, 4, 18),
   (5, 7, 15),
   (7, 5, 18),
   (5, 11, 18),
   (8, 6, 9),
   (6, 8, 14),
   (9, 6, 19),
   (6, 13, 19),
   (13, 6, 21),
   (6, 14, 21),
   (7, 8, 9),
   (7, 9, 15),
   (15, 9, 19),
   (11, 10, 20),
   (10, 12, 17),
   (10, 17, 20),
   (11, 16, 18),
   (16, 11, 20),
   (12, 13, 17),
   (17, 13, 21)]

def pairFaces := (pairs.map pairFin).toFinset
def triFaces := (triples.map triFin).toFinset

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem count_pairs : pairFaces.card = 60 := by decide +kernel
theorem count_triples : triFaces.card = 40 := by decide +kernel

theorem good_pairs : ∀ p ∈ pairs, p.1 ≠ p.2 ∧ edge p.1 p.2 = true :=
  fun p hp => of_decide_eq_true ((allList_iff (fun q : Pair =>
    decide (q.1 ≠ q.2 ∧ edge q.1 q.2 = true)) pairs).mp (by decide +kernel) p hp)

theorem good_triples : ∀ t ∈ triples, (triFin t).card = 3 :=
  fun t ht => of_decide_eq_true ((allList_iff (fun t : Triple =>
    decide ((triFin t).card = 3)) triples).mp (by decide +kernel) t ht)

def allLabels (P : Label → Bool) : Bool := allBelow (fun i => P (Fin.ofNat 22 i)) 22

theorem allLabels_of {P : Label → Bool} (h : allLabels P = true) (i : Label) :
    P i = true := by
  simpa [Fin.ofNat, Nat.mod_eq_of_lt i.isLt] using
    (allBelow_iff (fun k => P (Fin.ofNat 22 k)) 22).mp h i i.isLt

def pairsCover : Bool := allLabels fun i => allLabels fun j =>
  if edge i j then decide ({i,j} ∈ pairFaces) else true

def triplesCover : Bool := allLabels fun i => allLabels fun j =>
  if edge i j then allLabels fun k =>
    if edge i k && edge j k then decide ({i,j,k} ∈ triFaces) else true
  else true

def noFour : Bool := allLabels fun i => allLabels fun j =>
  if edge i j then allLabels fun k =>
    if edge i k && edge j k then allLabels fun l =>
      !(edge i l && edge j l && edge k l)
    else true
  else true

theorem pairsCover_ok : pairsCover = true := by decide +kernel
theorem triplesCover_ok : triplesCover = true := by decide +kernel
theorem noFour_ok : noFour = true := by decide +kernel

end T22.Face

