import T22.FaceMarkedPairing

noncomputable section
namespace T22.Labelled.Seal.Marked.Two
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset Piece
open Swift (compact compact_eq quote quote_eq)
open Rank.Labels Moment.Marked CAP.Enum

variable (b : Book) (a : Job)

def core (i j : Label) :=
  (quote (tag a.g.word i j)).minus (compact a.g i j)

theorem core_eq (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {i j : Label} (h : i < j) :
    Models pairLayout (core a i j) (a.corePoly i j) :=
  (quote_eq _).minus (compact_eq _ ok hb h)

def bill (i j : Label) (k : ℕ) : Entry :=
  let y := arg (a.variableFor i j) a.g.word i j k
  ((((core a i j).minus (a.gates.pack i j k)).minus (a.term i j k)).minus
    (packed (b.factorsAt i j k) y)).minus (rat (b.units i j) (10^30))

def check (i j : Label) (k : ℕ) :=
  precise (bill b a i j k) (arg (a.variableFor i j) a.g.word i j k) (b.tailAt i j k)

theorem bill_eq (ok : validStore a.g.rows = true) (hb : a.g.empty = true) {i j : Label} (h : i < j) (k : ℕ) :
    let y := expr (a.variableFor i j) a.g.word i j k
    Models pairLayout (bill b a i j k)
      (a.corePoly i j - a.gates.fee i j k - a.termPoly i j k -
        value (b.factorsAt i j k) y - C (b.fee i j)) :=
  have hq := arg_eq (a.variableFor i j) a.g.word i j k
  by
    unfold bill
    dsimp only
    exact ((((core_eq a ok hb h).minus (a.gates.gate_eq i j k)).minus (a.term_eq i j k)).minus
          (packed_eq (b.factorsAt i j k) hq)).minus
          ((Models.rat _ _ (by norm_num : 0 < (10:ℕ)^30)).congr
           (by simp only [Book.fee,Nat.cast_pow,Nat.cast_ofNat]))

theorem valid (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word)
    {i j : Label} (h : i < j) (hp : check b a i j (mode Y a.g.q i j) = true) :
    b.Valid a Y i j := by
  have hc := cube s h
  have hz := bounded s h (a.variableFor i j) (fun e => (Bool.and_eq_true_iff.mp e).2)
  have ht := precise_lower (bill_eq b a ok hb h _) (arg_eq _ _ _ _ _) hp hc hz
  have hn := nonneg (b.factorsAt i j (mode Y a.g.q i j)) hz
  have ha := s.s.minimal.1
  have hd : 0 < ‖Y i - Y j‖ := norm_sub_pos_iff.mpr (ha.1.ne h.ne)
  have upper := Minor.quote_bound a.g.word i j hc hd
    (by rw [point_value];exact chord_sq ha i j)
  have he := point_value a.g.word Y i j
  simp only [Job.corePoly,map_sub,eval_C,a.g.forms.eval_pairPoly Zero ha _ i j he,
    a.term_value s h] at ht
  unfold Book.Valid Book.gate
  linarith only [ht,hn,upper]

variable (hard : Bool)

def live (i j : Label) :=
  let m := cap a.g.q a.g.word i j
  let free := offered a.g.q a.g.word i j
  if hard && edge a.g.q i j then
    if free then check b a i j 3 else check b a i j m
  else
    (!free || check b a i j 3) && allBelow (check b a i j) (m+1)

def layer (i : ℕ) :=
  allBelow (fun j => !Nat.blt i j || live b a hard (vertex i) (vertex j)) 22

def Scan := Rank.Scalar.span (fun i => layer b a hard i = true) 0 21

theorem active {Y : Config} (s : Setup Y a.g.q a.g.word)
    (r : Required hard Y a.g.q a.g.word) {i j : Label}
    (ok : live b a hard i j = true) :
    check b a i j (mode Y a.g.q i j) = true := by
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
    (hb : a.g.empty = true) (h : Scan b a hard) (i j : Label) (ij : i < j) : b.Valid a Y i j :=
  have lt : i.val < j.val := ij
  have hi := Rank.Scalar.span.get (i:=i.val) h (Nat.zero_le _) (by omega)
  have act : live b a hard i j = true := by
    have e (v : Label) : vertex v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simpa only [Nat.blt_eq.mpr lt,Bool.not_true,Bool.false_or,e] using
      (allBelow_iff _ _).mp hi j.val j.isLt
  valid b a ok hb s ij (active b a hard s r act)

end T22.Labelled.Seal.Marked.Two
