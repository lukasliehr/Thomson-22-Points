import T22.FaceWideBasis

/-! On split edges use the individual chart witnesses. All other
pairs share an anchor proof over every possible lost path count. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Band
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open Rank.Labels Moment.Marked Piece
open scoped RealInnerProductSpace

open CAP.Enum
variable (b : Book) (a : Job) (w : ℕ)

def live (i j : Label) :=
  if a.variableFor i j then Two.live b a false i j
  else
    anchor b a w i j &&
    ((!offered a.g.q a.g.word i j || test b a w i j 3) &&
      allBelow (test b a w i j) (cap a.g.q a.g.word i j + 1))

def layer (i : ℕ) :=
  allBelow (fun j => !Nat.blt i j || live b a w (vertex i) (vertex j)) 22

def Scan := Rank.Scalar.span (fun i => layer b a w i = true) 0 21

theorem active (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word) {i j : Label} (h : i < j)
    (e : live b a w i j = true) : b.Valid a Y i j := by
  unfold live at e
  split at e
  · exact Two.valid b a ok hb s h (Two.active b a false s (fun z => (Bool.false_ne_true z).elim) e)
  · rename_i z
    obtain ⟨ha,hk⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hk
    refine anchor_sound b a w ok hb s h (Bool.eq_false_iff.mpr z) ha ?_
    unfold mode
    split
    · rename_i hz
      rw [included s hz,Bool.not_true,Bool.false_or] at u
      exact u
    exact (allBelow_iff _ _).mp v _ (Nat.lt_succ_of_le (cap_bound s i j))

theorem scanned {Y : Config} (s : Setup Y a.g.q a.g.word)
    (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    (h : Scan b a w) (i j : Label) (ij : i < j) : b.Valid a Y i j :=
  have lt : i.val < j.val := ij
  have hi := Rank.Scalar.span.get (i:=i.val) h (Nat.zero_le _) (by omega)
  have act : live b a w i j = true := by
    have e (v : Label) : vertex v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simpa only [Nat.blt_eq.mpr lt,Bool.not_true,Bool.false_or,e] using
      (allBelow_iff _ _).mp hi j.val j.isLt
  active b a w ok hb s ij act

end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scanned
