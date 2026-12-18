import T22.SplitFocus
import T22.SplitIndexSlice

/-! Interleave the inherited degree bound with whole-pivot and individual
priority tests. No graph beyond the current two orders is needed. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Gate
open Layers

def over (m : Table) (j : Nat) := Nat.blt 8 (population (m (vertex j)))

theorem over_sound {m : Table} {j : ℕ} (h : over m j = true) : ¬ Limited (Word m) :=
  fun lim => (Nat.blt_eq.mp h).not_ge ((pop_degree m (vertex j)).trans_le (lim _))

def admit (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  use (tag R s r) fun w =>
    if Nat.beq (Nat.shiftRight w 5) 1048575 then
      over (activeRows q n i R s r) (Nat.land w 31)
    else Flat.branch b q n i R s r

def sweep (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then whole q i R.order.fwd
  else checkLink q n i R && scan (admit b q n i R) R

def track (b : Flat) (n q z : ℕ) :=
  use q fun g =>
  if Nat.blt z 22 then over (parent g) z
  else allBelow (fun j => use (Nat.shiftRight z (slot 16 z j)) fun u =>
      sweep b g n (vertex j) (packetRing u)) n

def assigned (b : Flat) (n q : ℕ) (i : Vertex) : Prop :=
  Shortcut (edge q) i ∨ ∃ R, cycles q n i R = true ∧ prefixOK R = true ∧
    scan (admit b q n i R) R = true

variable {b : Flat} {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ}

theorem skip (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (cap : Limited (newEdge q n i R s r))
    (ok : admit b q n i R s r = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) :=
  if e : Nat.beq (Nat.shiftRight (tag R s r) 5) 1048575 = true then
    have h : over (activeRows q n i R s r) (Nat.land (tag R s r) 31) = true :=
      by simpa only [admit,use_eq,if_pos e] using ok
    False.elim (over_sound h ((rows_ok hq hn hi hc hp hs hr).symm ▸ cap))
  else Flat.branch_sound hq hn hi hc hp hs hr best (by simpa only [admit,use_eq,if_neg e] using ok)

theorem pick (hq : layout q = true) (hn : n < 22) (h : sweep b q n i R = true) :
    assigned b n q i :=
  if k : Nat.beq R.d 0 = true then
    Or.inl (whole_sound hq (show whole q i R.order.fwd = true from by simpa only [sweep,if_pos k] using h))
  else
    have ht : (checkLink q n i R && scan (admit b q n i R) R) = true :=
      by simpa only [sweep,if_neg k] using h
    let ⟨p,t⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨hc,hp⟩ := links_ok hn hq p
    Or.inr ⟨R,hc,hp,t⟩

theorem assigned.active (ok : assigned b n q i) : ∃ j, edge q i j = true :=
  ok.elim
    (fun ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ =>
      let ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
      ⟨j,hood_mem.mp hj⟩)
    (fun ⟨R,hc,_,_⟩ =>
      have h := (Bool.and_eq_true_iff.mp hc).1
      have ht := (Bool.and_eq_true_iff.mp h).1
      have h4 : 4 ≤ R.d := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
      ⟨R.order.fn 0,(eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp h).2 0)).trans
        (Nat.blt_eq.mpr (show 0 < R.d by omega))⟩)

theorem opens {z : ℕ} (hq : layout q = true) (hn : n < 22) (lim : Limited (edge q))
    (h : track b n q z = true) : Opens n q (fun g => g ∈ b.list) :=
  if low : Nat.blt z 22 = true then
    have t : over (parent q) z = true := by simpa only [track,use_eq,if_pos low] using h
    False.elim (over_sound t ((parent_eq hq).symm ▸ lim))
  else
    have all : ∀ i : Vertex, i.val < n → assigned b n q i :=
      fun i hi =>
        have hv := (allBelow_iff _ _).mp (show allBelow (fun j =>
          sweep b q n (vertex j) (packetRing (Nat.shiftRight z (slot 16 z j)))) n = true from
            by simpa only [track,use_eq,if_neg low] using h) i.val hi
        have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        pick hq hn (show sweep b q n i (packetRing (Nat.shiftRight z (slot 16 z i.val))) = true from
          by simpa only [e] using hv)
    ⟨fun j hj => (all j hj).active, fun j hj live =>
      let ⟨R,hc,hp,check⟩ := (all j hj).resolve_left live
      ⟨R,hc,fun _ _ hs hr ne best cap =>
        let ⟨g,hg,e⟩ := skip hq hn hj hc hp hs hr best cap (scan_sound check hs hr ne)
        ⟨g,e,hg⟩⟩⟩

def Slice (a b : Flat) (n lo hi : ℕ) :=
  ∀ j, lo ≤ j → j < hi → Limited (edge (a.row j)) → Opens n (a.row j) (fun g => g ∈ b.list)

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => track b n (a.row j) z && test a b n (Nat.succ j) h l

variable {a : Flat} {lo hi mid : ℕ}

theorem check {xs} (hn : n < 22) (ok : test a b n lo hi xs = true) : Slice a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact fun j jl ju => if e : lo = j then
      e ▸ (fun lim => opens (decorated_layout (a.key lo)) hn lim h)
      else ih t j (by omega) ju

theorem Slice.join (h : Slice a b n lo mid) (k : Slice a b n mid hi) : Slice a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Slice.next (h : Slice a b n 0 a.size) (hn : n < 22) (hs : Sufficient (n+1) b.list) :
    Sufficient n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ (fun lim => Focus.descend hn _ (h j (Nat.zero_le _) (List.mem_range.mp hj) lim) hs)

end T22.Split.Gate
#print axioms T22.Split.Gate.Slice.next
