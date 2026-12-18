import T22.SplitMask
import T22.SplitFreeze

/-! Keep the reply for a strictly better contraction in 26 bits. Only
the undecided splits carry a long routing ticket. The split prefixes and
the surrounding submatrix are shared by all children of the same pivot. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

def tag (R : Ring) (s r : Nat) :=
  slot 26 (Nat.shiftRight R.order.rev 110) (address s r)

def payload (R : Ring) (t : Nat) :=
  slot 220 (Nat.shiftRight R.order.fwd (Nat.add 132 (Nat.mul 22 R.d))) t

def detect (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :=
  probe (activeRows q n i R s r) i (vertex n) (R.order.fn (vertex s))
    (R.order.fn (vertex r)) (vertex (val w 0)) (vertex (val w 1))
    (vertex (val w 2)) (vertex (val w 3)) (vertex (val w 4))

def answer (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) (s r t : Nat) :=
  match b.lookup (Nat.land 2147483647 t) with
  | none => false
  | some g => matchBits q n i R s r g (Nat.shiftRight t 31)

def branch (b : Bank) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :=
  use (tag R s r) fun w =>
  if Nat.blt w 33554432 then detect q n i R s r w
  else use (payload R (Nat.sub w 33554432)) (answer b q n i R s r)

def splitCheck (b : Bank) (n : Nat) (a : Row) :=
  ready a.g && allBelow (fun j => match a.rings[j]? with
    | none => false
    | some R => checkLink a.g n (vertex j) R &&
       scan (branch b a.g n (vertex j) R) R) n

variable {b : Bank} {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ} {H : AdjTable}

theorem answer_sound (hb : b.good = true) (hl : b.layouts = true)
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d) (t : Nat)
    (ok : answer b q n i R s r t = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) :=
  match h : b.lookup (Nat.land 2147483647 t) with
  | none => False.elim (by simp only [answer,h] at ok; contradiction)
  | some g =>
    have ht : g ∈ b.list := List.mem_of_getElem? ((b.correct hb _).symm.trans h)
    have hu : compare q n i R s r g (Nat.shiftRight t 31) = true :=
      by simpa only [answer,h,matchBits_eq] using ok
    ⟨g,ht,compare_sound hq (Bank.checked hl ht) hn hi hc hp hs hr hu⟩

theorem branch_sound (hb : b.good = true) (hl : b.layouts = true)
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (ok : branch b q n i R s r = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) := by
  simp only [branch,use_eq] at ok
  exact if e : Nat.blt (tag R s r) 33554432 = true then
    False.elim (probe_sound (show probe (activeRows q n i R s r) i (vertex n)
      (R.order.fn (vertex s)) (R.order.fn (vertex r)) (vertex (val (tag R s r) 0))
      (vertex (val (tag R s r) 1)) (vertex (val (tag R s r) 2))
      (vertex (val (tag R s r) 3)) (vertex (val (tag R s r) 4)) = true
      from (if_pos e).symm.trans ok) ((rows_ok hq hn hi hc hp hs hr).symm ▸ best))
  else answer_sound hb hl hq hn hi hc hp hs hr _ ((if_neg e).symm.trans ok)

def PrefCovers (n : ℕ) (l : List Graph) : Prop :=
  ∀ H, Preferred n H → ∃ g ∈ l, Same (edge g) H

theorem Covers.pref {l : List Graph} (h : Covers n l) : PrefCovers n l :=
  fun _ e => h _ e.stack

def Staged (n : ℕ) (src : List Graph) (b : Bank) :=
  ∀ q ∈ src, ∃ row : Row, row.g = q ∧ splitCheck b n row = true

theorem block {rows : List Row} (h : allList (splitCheck b n) rows = true) :
    Staged n (rows.map Row.g) b :=
  fun _ hg =>
    let ⟨r,hr,e⟩ := List.mem_map.mp hg
    ⟨r,e,(allList_iff _ _).mp h r hr⟩

theorem Staged.join {a c : List Graph} (x : Staged n a b) (y : Staged n c b) :
    Staged n (a ++ c) b := fun q h => (List.mem_append.mp h).elim (x q) (y q)

theorem row_ok {row : Row} (ok : splitCheck b n row = true) :
    allRings row.g n row.rings (fun _ _ => true) = true :=
  let ⟨a,t⟩ := Bool.and_eq_true_iff.mp ok
  Bool.and_eq_true_iff.mpr ⟨(ready_eq _).symm.trans a,
    (allBelow_iff _ _).mpr fun j hj =>
      have e := (allBelow_iff _ _).mp t j hj
      match y : row.rings[j]? with
      | none => False.elim (by simp [y] at e)
      | some R => by simpa only [y,Bool.and_true] using
          ((Bool.and_eq_true_iff.mp (show (checkLink row.g n (vertex j) R &&
            scan (branch b row.g n (vertex j) R) R) = true from by simpa only [y] using e)).1)⟩

theorem row_scan {row : Row} (ok : splitCheck b n row = true) (hi : i.val < n)
    (hr : row.rings[i.val]? = some R) :
    scan (branch b row.g n i R) R = true :=
  have h := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp ok).2 i.val hi
  have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  (Bool.and_eq_true_iff.mp (show (checkLink row.g n i R &&
    scan (branch b row.g n i R) R) = true from by simpa only [hr,e] using h)).2

theorem PrefCovers.next {l : List Graph} (hn : 6 ≤ n ∧ n < 22) (h : PrefCovers n l)
    (hg : b.good = true) (hl : b.layouts = true) (ok : Staged n l b) :
    PrefCovers (n+1) b.list := by
  intro H hx
  cases hx with
  | oct => omega
  | contract c best size prev =>
    obtain ⟨q,hq,u⟩ := h _ prev
    obtain ⟨row,rfl,y⟩ := ok _ hq
    have order := row_ok y
    obtain ⟨i,_,_,_,hi,cut,graphs⟩ := c.selected best hn.2 size u (active hn.2 order)
    obtain ⟨R,hm,hr⟩ := next_member order i hi
    obtain ⟨s,r,a,d,k,same,best⟩ := pick_selected hn.2 order hr cut graphs
    have hq := Decode.sound (Bool.and_eq_true_iff.mp order).1
    obtain ⟨hc,hp⟩ := links_ok hn.2 hq hr
    obtain ⟨t,ht,hs⟩ := branch_sound hg hl hq hn.2 hi hc hp a d best
      (scan_sound (row_scan y hi hm) a d k)
    exact ⟨t,ht,transfer hs same⟩

end T22.Split.Layers
