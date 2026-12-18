import T22.RankCensusSweep

/-! The five-label and six-label obstruction tickets have disjoint tags.
Only the active part of each cyclic link is stored explicitly. -/
noncomputable section
namespace T22.Split.LowRank
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (shorter shorter_sound Agrees extend degree_eq head_eq)
def Slice (B : ℕ) (a b : Flat) (n lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → Eligible B n (edge (a.row j)) →
    PruneOpens n (a.row j) (Target B (n+1) b)

variable {b : Flat} {q n count B : ℕ} {i : Vertex} {R : Ring} {s r : ℕ}
variable {p : Equiv.Perm Vertex}
theorem scan_ok (h : Agrees R p) (ok : scan (admit B count b q n i R) R = true) :
    scan (admit B count b q n i (extend R p)) (extend R p) = true :=
  (allBelow_iff _ _).mpr fun r hr =>
    (allBelow_iff _ _).mpr fun s hs =>
      have hr' : r < R.d := hr
      have hs' : s < R.d := by change s < r-1 at hs; omega
      have check := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ok r hr') s hs
      by simpa only [same h hs' hr',legal,degree_eq] using check

def sweep (B count : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then familyHint q i R.order.fwd
  else shorter q n i R && scan (admit B count b q n i R) R

def link (B count : Nat) (b : Flat) (q n : Nat) (i : Vertex) (z : Nat) :=
  frcN (Nat.land 31 z) fun d =>
  frcN (Nat.shiftRight z 5) fun w =>
  let jump := Nat.add 110 (Nat.mul 26 (Nat.div (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) 2))
  frcN (if Nat.beq d 0 then w else Nat.shiftRight w jump) fun f =>
    sweep B count b q n i ⟨d,⟨f,w⟩,[]⟩

theorem link_eq (z : ℕ) :
    link B count b q n i z = sweep B count b q n i (packetRing z) := by
  simp only [link,Sym.forced,packetRing]

def track (B : ℕ) (b : Flat) (n q z : ℕ) :=
  frcN q fun g =>
  if Nat.blt z 22 then Nat.blt 7 (population (parent g (vertex z)))
  else frcN (fourCount (parent g)) fun count =>
    Nat.blt 25 (Nat.add count n) ||
    allBelow (fun j => frcN (Nat.shiftRight z (slot 16 z j)) fun u =>
      link B count b g n (vertex j) u) n

def assigned (B count : ℕ) (b : Flat) (n q : ℕ) (i : Vertex) : Prop :=
  Excluded (edge q) i ∨ ∃ R, cycles q n i R = true ∧ prefixOK R = true ∧
    scan (admit B count b q n i R) R = true

theorem pick (hq : layout q = true) (hn : n < 22) (h : sweep B count b q n i R = true) :
    assigned B count b n q i :=
  if k : Nat.beq R.d 0 = true then
    Or.inl (hint_sound hq (show familyHint q i R.order.fwd = true from by simpa only [sweep,if_pos k] using h))
  else
    have ht : (shorter q n i R && scan (admit B count b q n i R) R) = true :=
      by simpa only [sweep,if_neg k] using h
    let ⟨p,t⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨g,ag,hc,hp⟩ := shorter_sound hq hn p
    Or.inr ⟨_,hc,hp,scan_ok ag t⟩

theorem assigned.active (ok : assigned B count b n q i) : ∃ j, edge q i j = true :=
  ok.elim
    Excluded.active
    (fun ⟨R,hc,_,_⟩ =>
      have h := (Bool.and_eq_true_iff.mp hc).1
      have ht := (Bool.and_eq_true_iff.mp h).1
      have h4 : 4 ≤ R.d := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
      ⟨R.order.fn 0,(eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp h).2 0)).trans
        (Nat.blt_eq.mpr (show 0 < R.d by omega))⟩)

theorem track_eq (z : ℕ) :
    track B b n q z =
    (if Nat.blt z 22 then Nat.blt 7 (population (parent q (vertex z)))
      else Nat.blt 25 (Nat.add (fourCount (parent q)) n) ||
        allBelow (fun j =>
          sweep B (fourCount (parent q)) b q n (vertex j)
            (packetRing (Nat.shiftRight z (slot 16 z j)))) n) := by
  simp only [track,Sym.forced,link_eq]

theorem opens {z : ℕ} (hq : layout q = true) (hn : n < 22)
    (lim : Eligible B n (edge q))
    (h : track B b n q z = true) : PruneOpens n q (Target B (n+1) b) := by
  rw [track_eq] at h
  split at h
  · rw [Nat.blt_eq,pop_degree,parent_eq hq] at h
    exact False.elim (h.not_ge (Refined.lowerSeven lim.1 _))
  obtain l | rows := Bool.or_eq_true_iff.mp h
  · rw [Nat.blt_eq,fourCount_sound,parent_eq hq] at l
    exact False.elim ((not_lt_of_ge lim.1.few) l)
  have all : ∀ i : Vertex, i.val < n → assigned B (fourCount (parent q)) b n q i := by
    intro i hi
    have hv := (allBelow_iff _ _).mp rows i.val hi
    have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [e] at hv
    exact pick hq hn hv
  refine ⟨fun j hj => (all j hj).active, ?_⟩
  intro hv j hj live
  obtain ⟨R,hc,hp,t⟩ := (all j hj).resolve_left live
  refine ⟨R,hc,?_⟩
  intro s r hs hr ne best cap pv
  exact skip hq hn hj hc hp hs hr best cap pv hv (scan_sound t hs hr ne)

def test (B : ℕ) (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => track B b n (a.row j) z && test B a b n (Nat.succ j) h l

variable {a : Flat} {lo hi mid : ℕ}

theorem check {xs} (hn : n < 22) (ok : test B a b n lo hi xs = true) : Slice B a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact fun j jl ju => if e : lo = j then
      e ▸ (fun lim => opens (decorated_layout (a.key lo)) hn lim h)
      else ih t j (by omega) ju

theorem Slice.join (h : Slice B a b n lo mid) (k : Slice B a b n mid hi) :
    Slice B a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Slice.go (h : Slice B a b n lo hi) (hn : n < 22)
    (next : Joint.Visits B (n+1) b.list) (j) (jl : lo ≤ j) (ju : j < hi)
    (cap : Restrict.Bounds 3 0 n (edge (a.row j))) (lim : JointLimit B n (edge (a.row j))) :
    Joint.Tree B n (a.row j) :=
  Joint.Tree.go hn _ (.inl (h j jl ju ⟨cap,lim⟩))
    (fun t ht c m => next t (ht.resolve_right (fun bad => bad ⟨c,m⟩)) c m)

theorem Slice.next (h : Slice B a b n 0 a.size) (hn : n < 22)
    (next : Joint.Visits B (n+1) b.list) : Joint.Visits B n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ h.go hn next j (Nat.zero_le _) (List.mem_range.mp hj)

end T22.Split.LowRank
#print axioms T22.Split.LowRank.check
#print axioms T22.Split.LowRank.Slice.next
