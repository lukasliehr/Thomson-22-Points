import T22.FaceMarkedLive

/-! At most one row per cut vertex is reduced by the kernel at a time.
In an exact marking a contact has its prescribed number of missing
neighbors. Otherwise every possible count is checked. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Piece.Book
open Rank.Labels Moment.Marked CAP.Enum

variable (b : Book) (a : Job) (hard : Bool)

def live (i j : Label) :=
  let m := cap a.g.q a.g.word i j
  let free := offered a.g.q a.g.word i j
  if hard && edge a.g.q i j then
    if free then b.check a i j 3 else b.check a i j m
  else
    (!free || b.check a i j 3) && allBelow (b.check a i j) (m+1)

def layer (i : ℕ) :=
  allBelow (fun j => !Nat.blt i j || b.live a hard (vertex i) (vertex j)) 22

def Scan := Rank.Scalar.span (fun i => b.layer a hard i = true) 0 21

theorem active {Y : Config} (s : Setup Y a.g.q a.g.word)
    (r : Required hard Y a.g.q a.g.word) {i j : Label}
    (ok : b.live a hard i j = true) :
    b.check a i j (mode Y a.g.q i j) = true := by
  unfold live at ok
  dsimp only at ok
  split at ok
  · rename_i e
    have he := r (Bool.and_eq_true_iff.mp e).1
    split at ok
    · rename_i u
      rw [mode,if_pos (he _ _ u)]
      exact ok
    · rename_i u
      rw [mode,if_neg (mt (included s) u),cap_of_exact s he]
      exact ok
  · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    unfold mode
    split
    · rename_i e
      rw [included s e,Bool.not_true,Bool.false_or] at u
      exact u
    exact (allBelow_iff _ _).mp v _ (Nat.lt_succ_of_le (cap_bound s i j))

theorem scanned {Y : Config} (s : Setup Y a.g.q a.g.word)
    (r : Required hard Y a.g.q a.g.word) (ok : validStore a.g.rows = true)
    (h : b.Scan a hard) (i j : Label) (ij : i < j) : b.Valid a Y i j :=
  have lt : i.val < j.val := ij
  have hi := Rank.Scalar.span.get (i:=i.val) h (Nat.zero_le _) (by omega)
  have act : b.live a hard i j = true := by
    have e (v : Label) : vertex v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simpa only [Nat.blt_eq.mpr lt,Bool.not_true,Bool.false_or,e] using
      (allBelow_iff _ _).mp hi j.val j.isLt
  b.valid a ok s ij (b.active a hard s r act)

end T22.Labelled.Seal.Marked.Piece.Book
