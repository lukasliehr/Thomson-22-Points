import T22.RankCensusPredict

/-! Faster restricted ring scan with both parent counts forced once. -/
noncomputable section
namespace T22.Split.LowRank.Fast
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (shorter shorter_sound Agrees extend degree_eq head_eq)
def admit (B count high : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  frcN (tag R s r) fun w =>
    if Nat.blt w 67108861 then Sym.extra count b q n i R s r
    else if Nat.beq w 67108863 then mark q R s
    else if Nat.beq w 67108862 then mark q R r
    else estimate B n count high q R s r

variable {B n q s r count high : ℕ} {i : Vertex} {R : Ring} {b : Flat}
variable {p : Equiv.Perm Vertex}

theorem same (h : Agrees R p) (hs : s < R.d) (hr : r < R.d) :
    admit B count high b q n i (extend R p) s r = admit B count high b q n i R s r := by
  simp only [admit,Sym.forced,Sym.extra_eq,Five.same h hs hr,Short.tag_ext,
    mark,Short.head_eq h hs,Short.head_eq h hr,estimate,Short.degree_eq]

theorem skip (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (cap : Layers.Budget (newEdge q n i R s r) (n+1))
    (pv : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n))
    (free : Vacant q n)
    (ok : admit B (fourCount (parent q)) (seven (parent q)) b q n i R s r = true) :
    ∃ t, Same (newEdge q n i R s r) (edge t) ∧ Target B (n+1) b t := by
  apply LowRank.skip hq hn hi hc hp hs hr best cap pv free
  have arc : SliceArc q n i R s r := ⟨free,hn,hi,hc,hs,hr⟩
  simpa only [admit,LowRank.admit,Sym.forced,predict arc hq hp] using ok

theorem scan_ok (h : Agrees R p) (ok : scan (admit B count high b q n i R) R = true) :
    scan (admit B count high b q n i (extend R p)) (extend R p) = true :=
  (allBelow_iff _ _).mpr fun r hr =>
    (allBelow_iff _ _).mpr fun s hs =>
      have hr' : r < R.d := hr
      have hs' : s < R.d := by change s < r-1 at hs; omega
      have check := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ok r hr') s hs
      by simpa only [same h hs' hr',legal,degree_eq] using check

def sweep (B count high : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then familyHint q i R.order.fwd
  else shorter q n i R && scan (admit B count high b q n i R) R

def link (B count high : Nat) (b : Flat) (q n : Nat) (i : Vertex) (z : Nat) :=
  frcN (Nat.land 31 z) fun d =>
  frcN (Nat.shiftRight z 5) fun w =>
  let jump := Nat.add 110 (Nat.mul 26 (Nat.div (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) 2))
  frcN (if Nat.beq d 0 then w else Nat.shiftRight w jump) fun f =>
    sweep B count high b q n i ⟨d,⟨f,w⟩,[]⟩

theorem link_eq (z : ℕ) :
    link B count high b q n i z = sweep B count high b q n i (packetRing z) := by
  simp only [link,Sym.forced,packetRing]

def track (B : ℕ) (b : Flat) (n q z : ℕ) :=
  frcN q fun g =>
  if Nat.blt z 22 then Nat.blt 7 (population (parent g (vertex z)))
  else frcN (fourCount (parent g)) fun count =>
  frcN (seven (parent g)) fun high =>
    Nat.blt 25 (Nat.add count n) ||
    allBelow (fun j => frcN (Nat.shiftRight z (slot 16 z j)) fun u =>
      link B count high b g n (vertex j) u) n

def assigned (B count high : ℕ) (b : Flat) (n q : ℕ) (i : Vertex) : Prop :=
  Excluded (edge q) i ∨ ∃ R, cycles q n i R = true ∧ prefixOK R = true ∧
    scan (admit B count high b q n i R) R = true

theorem pick (hq : layout q = true) (hn : n < 22) (h : sweep B count high b q n i R = true) :
    assigned B count high b n q i :=
  if k : Nat.beq R.d 0 = true then
    Or.inl (hint_sound hq (show familyHint q i R.order.fwd = true from by simpa only [sweep,if_pos k] using h))
  else
    have ht : (shorter q n i R && scan (admit B count high b q n i R) R) = true :=
      by simpa only [sweep,if_neg k] using h
    let ⟨p,t⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨g,ag,hc,hp⟩ := shorter_sound hq hn p
    Or.inr ⟨_,hc,hp,scan_ok ag t⟩

theorem assigned.active (ok : assigned B count high b n q i) : ∃ j, edge q i j = true :=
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
          sweep B (fourCount (parent q)) (seven (parent q)) b q n (vertex j)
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
  have all : ∀ i : Vertex, i.val < n → assigned B (fourCount (parent q)) (seven (parent q)) b n q i := by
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

end T22.Split.LowRank.Fast
#print axioms T22.Split.LowRank.Fast.check
