import T22.SplitBill
import T22.SplitPacket

/-! Replay the final inverse split. Ties require a true graph match.
The packet contains either a graph word, or a full permutation referring
to an existing stream and row. -/
noncomputable section
namespace T22.Split.Terminal
open Layers CAP CAP.Enum Rank.Labels

def poolRef (z : ℕ) := Nat.land 7 (Nat.shiftRight z 1)
def rowRef (z : ℕ) := Nat.land 1048575 (Nat.shiftRight z 4)
def relabel (z : ℕ) := Nat.shiftRight z 24
def offset (R : Ring) (k : ℕ) :=
  slot 235 (Nat.shiftRight R.order.fwd (Nat.add 132 (Nat.mul 22 R.d))) k

def finish (D q : ℕ) (i : Vertex) (R : Ring) (s r p : ℕ) :=
  if Nat.beq (bit p 0) 0 then
    use (decorate (Nat.shiftRight p 1)) fun g =>
      direct q 21 i R s r g && reject D g
  else
    match Census.pools[poolRef p]? with
    | none => false
    | some b => Nat.blt (rowRef p) b.size &&
      matchBits q 21 i R s r (decorate (b.row (rowRef p))) (relabel p)

def check (D q : ℕ) (i : Vertex) (R : Ring) (s r : Nat) :=
  use (tag R s r) fun w =>
  if Nat.blt w 33554432 then detect q 21 i R s r w
  else use (offset R (Nat.sub w 33554432)) (finish D q i R s r)

def valid (D : ℕ) (a : Row) :=
  ready a.g && allBelow (fun j => match a.rings[j]? with
    | none => false
    | some R => checkLink a.g 21 (vertex j) R &&
       scan (check D a.g (vertex j) R) R) 21

variable {q D s r : ℕ} {i : Vertex} {R : Ring}

theorem decorate_edges (g : ℕ) (i j : Vertex) :
    edge (decorate g) i j = edge g i j :=
  (plain_edge _ _ _).symm.trans
    ((congrArg (fun t => edge t i j) (plain_decorate g)).trans (plain_edge g i j))

theorem finish_ok (hq : layout q = true) (hi : i.val < 21)
    (hc : cycles q 21 i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (p : Nat) (ok : finish D q i R s r p = true) :
    ∃ g, Same (newEdge q 21 i R s r) (edge g) ∧ ExactEndpoint D g :=
  if e : Nat.beq (bit p 0) 0 = true then
    let z := Nat.shiftRight p 1
    have ht : (direct q 21 i R s r (decorate z) && reject D (decorate z)) = true :=
      by simpa only [finish,if_pos e,use_eq] using ok
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp ht
    ⟨_,compare_sound hq (decorated_layout _) (by decide) hi hc hp hs hr
       ((direct_eq _ _ _ _ _ _ _).symm.trans a), reject_ok (decorated_layout _) b⟩
  else
    match h : Census.pools[poolRef p]? with
    | none => False.elim (by simp only [finish,if_neg e,h] at ok;contradiction)
    | some b =>
      let g := b.row (rowRef p)
      have ht : (Nat.blt (rowRef p) b.size && compare q 21 i R s r (decorate g) (relabel p)) = true :=
        by simpa only [finish,if_neg e,h,matchBits_eq] using ok
      let ⟨a,u⟩ := Bool.and_eq_true_iff.mp ht
      ⟨_,compare_sound hq (decorated_layout _) (by decide) hi hc hp hs hr u,
        fun _ _ => ⟨g,⟨b,List.mem_of_getElem? h,rowRef p,Nat.blt_eq.mp a,rfl⟩,
          Equiv.refl _,fun i j => (decorate_edges g i j).symm⟩⟩


theorem split_ok (hq : layout q = true) (hi : i.val < 21)
    (hc : cycles q 21 i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (best : Best (newEdge q 21 i R s r) i (vertex 21))
    (ok : check D q i R s r = true) :
    ∃ g, Same (newEdge q 21 i R s r) (edge g) ∧ ExactEndpoint D g := by
  simp only [check,use_eq] at ok
  exact if e : Nat.blt (tag R s r) 33554432 = true then
    False.elim (probe_sound (show probe (activeRows q 21 i R s r) i (vertex 21)
      (R.order.fn (vertex s)) (R.order.fn (vertex r)) (vertex (val (tag R s r) 0))
      (vertex (val (tag R s r) 1)) (vertex (val (tag R s r) 2))
      (vertex (val (tag R s r) 3)) (vertex (val (tag R s r) 4)) = true
      from (if_pos e).symm.trans ok) ((rows_ok hq (by decide) hi hc hp hs hr).symm ▸ best))
  else finish_ok hq hi hc hp hs hr _ ((if_neg e).symm.trans ok)

theorem terminal_sound {a : Row} (ok : valid D a = true) : Tail D 21 a.g :=
  let ⟨h₀,rows⟩ := Bool.and_eq_true_iff.mp ok
  have hq := Decode.sound ((ready_eq a.g).symm.trans h₀)
  have order : allRings a.g 21 a.rings (fun _ _ => true) = true :=
    Bool.and_eq_true_iff.mpr ⟨(ready_eq a.g).symm.trans h₀,
      (allBelow_iff _ _).mpr fun j hj =>
        have e := (allBelow_iff _ _).mp rows j hj
        match y : a.rings[j]? with
        | none => False.elim (by simp [y] at e)
        | some R => by simpa only [y,Bool.and_true] using
            ((Bool.and_eq_true_iff.mp (show (checkLink a.g 21 (vertex j) R &&
              scan (check D a.g (vertex j) R) R) = true from by simpa only [y] using e)).1)⟩
  .grow (by decide) a.rings order (ExactEndpoint D) (fun _ => Tail.endRow) fun i R hi he s r hs hr ne best =>
    have h := (allBelow_iff _ _).mp rows i.val hi
    have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have tests : (checkLink a.g 21 i R && scan (check D a.g i R) R) = true :=
      by simpa only [he,e] using h
    let ⟨link,c⟩ := Bool.and_eq_true_iff.mp tests
    let ⟨hc,hp⟩ := links_ok (by decide) hq link
    split_ok hq hi hc hp hs hr best (scan_sound c hs hr ne)

end T22.Split.Terminal
