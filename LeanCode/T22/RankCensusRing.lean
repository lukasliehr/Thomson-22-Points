import T22.RankCensusMask

/-! The ring enumerator omits a position precisely when the incidence
mask proves that no permitted pair of markers can occur there. -/
noncomputable section
namespace T22.Split.LowRank.Shift
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (shorter shorter_sound Agrees extend degree_eq head_eq)
variable {q n s r m z count high : ℕ} {i : Vertex} {R : Ring} {b : Flat}
variable {p : Equiv.Perm Vertex}

theorem scan_ok (h : Agrees R p) (ok : scan (admit count high b q n i R) R = true) :
    scan (admit count high b q n i (extend R p)) (extend R p) = true :=
  (allBelow_iff _ _).mpr fun r hr =>
    (allBelow_iff _ _).mpr fun s hs =>
      have hr' : r < R.d := hr
      have hs' : s < R.d := by change s < r-1 at hs; omega
      have check := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ok r hr') s hs
      by simpa only [same h hs' hr',legal,degree_eq] using check

def sweep (count high : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then familyHint q i R.order.fwd
  else shorter q n i R && scan (admit count high b q n i R) R

def link (count high : Nat) (b : Flat) (q n : Nat) (i : Vertex) (z : Nat) :=
  frcN (Nat.land 31 z) fun d =>
  frcN (Nat.shiftRight z 5) fun w =>
  let jump := Nat.add 110 (Nat.mul 26 (Nat.div (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) 2))
  frcN (if Nat.beq d 0 then w else Nat.shiftRight w jump) fun f =>
    sweep count high b q n i ⟨d,⟨f,w⟩,[]⟩

theorem link_eq (z : ℕ) :
    link count high b q n i z = sweep count high b q n i (packetRing z) := by
  simp only [link,Sym.forced,packetRing]

def assigned (count high : ℕ) (b : Flat) (n q : ℕ) (i : Vertex) : Prop :=
  Excluded (edge q) i ∨ ∃ R, cycles q n i R = true ∧ prefixOK R = true ∧
    scan (admit count high b q n i R) R = true

theorem pick (hq : layout q = true) (hn : n < 22) (h : sweep count high b q n i R = true) :
    assigned count high b n q i :=
  if k : Nat.beq R.d 0 = true then
    Or.inl (hint_sound hq (show familyHint q i R.order.fwd = true from by simpa only [sweep,if_pos k] using h))
  else
    have ht : (shorter q n i R && scan (admit count high b q n i R) R) = true :=
      by simpa only [sweep,if_neg k] using h
    let ⟨p,t⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨g,ag,hc,hp⟩ := shorter_sound hq hn p
    Or.inr ⟨_,hc,hp,scan_ok ag t⟩

theorem assigned.active (ok : assigned count high b n q i) : ∃ j, edge q i j = true :=
  ok.elim
    Excluded.active
    (fun ⟨R,hc,_,_⟩ =>
      have h := (Bool.and_eq_true_iff.mp hc).1
      have ht := (Bool.and_eq_true_iff.mp h).1
      have h4 : 4 ≤ R.d := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
      ⟨R.order.fn 0,(eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp h).2 0)).trans
        (Nat.blt_eq.mpr (show 0 < R.d by omega))⟩)


def one (b : Flat) (n q m count high z : ℕ) (i : Vertex) :=
  frcN (slot 16 z i.val) fun k =>
    if Nat.beq k 0 then Nat.blt 0 (parent q i) && sealed n q m count high i
    else frcN (Nat.shiftRight z k) (link count high b q n i)

def run (b : Flat) (n q m z : ℕ) :=
  listed q m &&
    frcN (population m) fun count => frcN (seven (parent q)) fun high =>
      allBelow (fun j => one b n q m count high z (vertex j)) n

def track (b : Flat) (n q z : ℕ) :=
  frcN q fun g => frcN (Nat.land 4194303 z) fun m =>
    frcN (Nat.shiftRight z 22) (run b n g m)

theorem one_ok (hq : layout q = true) (hn : n < 22) (masks : listed q m = true)
    (ok : one b n q m (fourCount (parent q)) (seven (parent q)) z i = true) :
    (∃ j, edge q i j = true) ∧
    (Strict.Permit (edge q) n i →
      assigned (fourCount (parent q)) (seven (parent q)) b n q i) := by
  rw [one,Sym.forced] at ok
  split at ok
  · obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨PairSkip.active hq a,fun p => False.elim (sealed_ok hq masks h p)⟩
  · rw [Sym.forced,link_eq] at ok
    exact ⟨(pick hq hn ok).active,fun _ => pick hq hn ok⟩

theorem opens (hq : layout q = true) (hn : n < 22) (h : track b n q z = true) :
    Strict.Opens n q (Target 3 (n+1) b) := by
  rw [track,Sym.forced,Sym.forced,Sym.forced,run] at h
  obtain ⟨masks,checks⟩ := Bool.and_eq_true_iff.mp h
  rw [Sym.forced,Sym.forced,count_eq hq masks] at checks
  have all (j : Vertex) (hj : j.val < n) :
      (∃ k, edge q j k = true) ∧
      (Strict.Permit (edge q) n j →
        assigned (fourCount (parent q)) (seven (parent q)) b n q j) := by
    have e := (allBelow_iff _ _).mp checks j.val hj
    rw [show vertex j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at e
    exact one_ok hq hn masks e
  refine ⟨fun j hj => (all j hj).1,?_⟩
  intro free j hj live permit
  obtain ⟨R,hc,hp,scan⟩ := ((all j hj).2 permit).resolve_left live
  refine ⟨R,hc,?_⟩
  intro s r hs hr legal best cap pv shape
  exact skip hq hn hj hc hp hs hr best cap pv shape free (scan_sound scan hs hr legal)

end T22.Split.LowRank.Shift
#print axioms T22.Split.LowRank.Shift.opens
