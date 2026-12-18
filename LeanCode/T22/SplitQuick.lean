import T22.SplitPlanStep
import T22.SplitIndexSlice

/-! Interleave the inherited degree bound with whole-pivot and individual
priority tests. No graph beyond the current two orders is needed. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Quick
open Layers


/-- One census of degree-four vertices is reused across all pivots.
The stronger marker and near-arc conditions use the parent matrix. -/
def admit (count : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  !sourceGate count n (parent q) R s r || Gate.admit b q n i R s r

def sweep (count : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then whole q i R.order.fwd
  else checkLink q n i R && scan (admit count b q n i R) R

def track (b : Flat) (n q z : ℕ) :=
  use q fun g =>
  if Nat.blt z 22 then Gate.over (parent g) z
  else use (fourCount (parent g)) fun count =>
    Nat.blt 26 (Nat.add count n) ||
    allBelow (fun j => use (Nat.shiftRight z (slot 16 z j)) fun u =>
      sweep count b g n (vertex j) (packetRing u)) n

def assigned (count : ℕ) (b : Flat) (n q : ℕ) (i : Vertex) : Prop :=
  Shortcut (edge q) i ∨ ∃ R, cycles q n i R = true ∧ prefixOK R = true ∧
    scan (admit count b q n i R) R = true

variable {b : Flat} {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ}

variable {count : ℕ}

theorem skip (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (cap : Layers.Budget (newEdge q n i R s r) (n+1))
    (pv : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n))
    (hv : Vacant q n)
    (ok : admit (fourCount (parent q)) b q n i R s r = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) :=
  have pre := sourceGate_ok hq hn hi hc hs hr hv pv
  Gate.skip hq hn hi hc hp hs hr best cap.1
    ((Bool.or_eq_true_iff.mp ok).resolve_left (by rw [pre];decide))

theorem pick (hq : layout q = true) (hn : n < 22) (h : sweep count b q n i R = true) :
    assigned count b n q i :=
  if k : Nat.beq R.d 0 = true then
    Or.inl (whole_sound hq (show whole q i R.order.fwd = true from by simpa only [sweep,if_pos k] using h))
  else
    have ht : (checkLink q n i R && scan (admit count b q n i R) R) = true :=
      by simpa only [sweep,if_neg k] using h
    let ⟨p,t⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨hc,hp⟩ := links_ok hn hq p
    Or.inr ⟨R,hc,hp,t⟩

theorem assigned.active (ok : assigned count b n q i) : ∃ j, edge q i j = true :=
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

theorem opens {z : ℕ} (hq : layout q = true) (hn : n < 22)
    (lim : Layers.Budget (edge q) n)
    (h : track b n q z = true) : PivotOpens n q (fun g => g ∈ b.list) :=
  if low : Nat.blt z 22 = true then
    have t : Gate.over (parent q) z = true := by simpa only [track,use_eq,if_pos low] using h
    False.elim (Gate.over_sound t ((parent_eq hq).symm ▸ lim.1))
  else
    let count := fourCount (parent q)
    have small : Nat.blt 26 (Nat.add count n) = false :=
      Bool.eq_false_iff.mpr fun e => (not_lt_of_ge lim.2)
        (by simpa only [count,fourCount_sound,parent_eq hq,Nat.add_eq] using Nat.blt_eq.mp e)
    have all : ∀ i : Vertex, i.val < n → assigned count b n q i :=
      fun i hi =>
        have hv := (allBelow_iff _ _).mp (show allBelow (fun j =>
          sweep count b q n (vertex j) (packetRing (Nat.shiftRight z (slot 16 z j)))) n = true from
            by simpa only [track,use_eq,if_neg low,show fourCount (parent q) = count from rfl,
              small,Bool.false_or] using h) i.val hi
        have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        pick hq hn (show sweep count b q n i (packetRing (Nat.shiftRight z (slot 16 z i.val))) = true from
          by simpa only [e] using hv)
    ⟨fun j hj => (all j hj).active, fun hv j hj live =>
      let ⟨R,hc,hp,check⟩ := (all j hj).resolve_left live
      ⟨R,hc,fun _ _ hs hr ne best cap pv =>
        let ⟨g,hg,e⟩ := skip hq hn hj hc hp hs hr best cap pv hv (scan_sound check hs hr ne)
        ⟨g,e,hg⟩⟩⟩

def Slice (a b : Flat) (n lo hi : ℕ) :=
  ∀ j, lo ≤ j → j < hi → Layers.Budget (edge (a.row j)) n → PivotOpens n (a.row j) (fun g => g ∈ b.list)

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

theorem Slice.next (h : Slice a b n 0 a.size) (hn : n < 22) (hs : Advanceable (n+1) b.list) :
    Advanceable n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ (fun lim => PlanStep.descend hn _ (h j (Nat.zero_le _) (List.mem_range.mp hj) lim) hs)

end T22.Split.Quick
#print axioms T22.Split.Quick.Slice.next
