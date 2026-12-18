import T22.SplitStrict
import T22.RankCensusSparse

/-! Reject all choices at a pivot directly from its incidence with the
two specified fours. This version uses the strict-trace strengthening
of the old contraction criterion. -/
noncomputable section
namespace T22.Split.LowRank.Sparse
open CAP CAP.Enum Rank.Labels Layers Finset

variable {q z s r high : ℕ} {x y i : Vertex} {b : Flat}

theorem no_permit (p : Twins (edge q) x y) (s : Few (edge q) i) :
    ¬ Strict.Permit (edge q) 21 i := by
  rintro ⟨a,b,ia,ib,ab,_,hit⟩
  have h := s a b ab ia ib
  have t := p.count
  unfold Strict.Enough at hit
  omega

def one (b : Flat) (q high z : ℕ) (x y i : Vertex) :=
  if off q high x y i then Nat.blt 0 (population (parent q i))
  else frcN (Nat.shiftRight z (slot 16 z i.val)) (Fast.link 3 2 high b q 21 i)

def run (b : Flat) (q high z : ℕ) (x y : Vertex) :=
  Nat.beq (fourCount (parent q)) 2 && Nat.ble 1 high && (x != y) &&
    Nat.beq (population (parent q x)) 4 && Nat.beq (population (parent q y)) 4 &&
    allBelow (fun j => one b q high z x y (vertex j)) 21

def test (b : Flat) (q z : ℕ) :=
  frcN q fun g => frcN (seven (parent g)) fun h =>
    frcN (Nat.shiftRight z 10) fun w =>
      run b g h w (vertex (val z 0)) (vertex (val z 1))

theorem one_ok (hq : layout q = true) (p : Twins (edge q) x y)
    (pos : 1 ≤ sevens (edge q))
    (h : one b q (seven (parent q)) z x y i = true) :
    (∃ j, edge q i j = true) ∧
    (Strict.Permit (edge q) 21 i →
      Fast.assigned 3 (fourCount (parent q)) (seven (parent q)) b 21 q i) := by
  unfold one at h
  split at h
  next f =>
    rw [Nat.blt_eq,pop_degree,parent_eq hq] at h
    obtain ⟨j,hj⟩ := card_pos.mp h
    rw [seven_sound,parent_eq hq] at f
    exact ⟨⟨j,hood_mem.mp hj⟩,fun hit => False.elim (no_permit p (off_sound p hq pos f) hit)⟩
  next =>
    rw [Sym.forced,Fast.link_eq] at h
    have active := Fast.pick hq (by decide : 21 < 22) h
    exact ⟨active.active,fun _ => by rw [fourCount_sound,parent_eq hq,p.count];exact active⟩

theorem run_ok (hq : layout q = true) (h : run b q (seven (parent q)) z x y = true) :
    Strict.Opens 21 q (Target 3 22 b) := by
  simp only [run,Bool.and_eq_true_iff,Nat.beq_eq,Nat.ble_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨count,top⟩,ne⟩,lx⟩,ly⟩,all⟩ := h
  rw [fourCount_sound,parent_eq hq] at count
  rw [seven_sound,parent_eq hq] at top
  rw [pop_degree,parent_eq hq] at lx ly
  have tw : Twins (edge q) x y := ⟨count,ne,lx,ly⟩
  have valid (i : Vertex) (hi : i.val < 21) : one b q (seven (parent q)) z x y i = true := by
    have e := (allBelow_iff _ _).mp all i.val hi
    rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
    exact e
  refine ⟨fun i hi => (one_ok hq tw top (valid i hi)).1,?_⟩
  intro free i hi live permit
  have h := (one_ok hq tw top (valid i hi)).2 permit
  obtain ⟨R,hc,hp,scan⟩ := h.resolve_left live
  refine ⟨R,hc,?_⟩
  intro s r hs hr legal best cap pv _
  exact Fast.skip hq (by decide) hi hc hp hs hr best cap pv free (scan_sound scan hs hr legal)

theorem test_ok (hq : layout q = true) (h : test b q z = true) :
    Strict.Opens 21 q (Target 3 22 b) := by
  rw [test,Sym.forced,Sym.forced,Sym.forced] at h
  exact run_ok hq h

end T22.Split.LowRank.Sparse
#print axioms T22.Split.LowRank.Sparse.test_ok
