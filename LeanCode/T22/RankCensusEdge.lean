import T22.RankCensusShift

/-! Along a saturated star split, the opposite edge is contained
in the intersection of two marked neighborhoods. Its size is often
zero or one, and otherwise a single pair of labels usually suffices. -/
noncomputable section
namespace T22.Split.LowRank.Narrow
open CAP CAP.Enum Rank.Labels Layers Finset
open Stars (bitAt attempt parent_adj)
variable {q m z u w k : ℕ} {dst : Flat} {a b i j x y : Vertex}

def slot42 (z k : ℕ) := slot 42 (Nat.shiftRight z 25) k

def inspect (dst : Flat) (q z k : ℕ) (a b : Vertex) :=
  frcN (Nat.land (parent q a) (parent q b)) fun m =>
    Nat.blt (population m) 2 ||
    frcN (slot42 z k) fun u =>
      let x := vertex (val u 0)
      let y := vertex (val u 1)
      included m (Nat.lor (bitAt x.val) (bitAt y.val)) &&
        (!testEdge (parent q) x y ||
          attempt dst q 20 a x y (Nat.shiftRight u 10) (Nat.shiftRight z 151))

def Pair (dst : Flat) (q : ℕ) (a b : Vertex) : Prop :=
  ∀ i j, edge q i j = true → Corners (edge q) i j a b →
    Best (Layers.star (edge q) 20 i j) i (vertex 20) →
    Budget (Layers.star (edge q) 20 i j) 21 →
    ∃ t, Same (Layers.star (edge q) 20 i j) (edge t) ∧ t ∈ dst.list

theorem Pair.flip (h : Pair dst q a b) : Pair dst q b a :=
  fun i j ij c => h i j ij ⟨c.1.symm,c.2.2.2.1,c.2.2.2.2,c.2.1,c.2.2.1⟩

theorem two (h : included m (Nat.lor (bitAt x.val) (bitAt y.val)) = true)
    (hi : m.testBit i.val = true) (hj : m.testBit j.val = true) (ij : i ≠ j) :
    (x = i ∧ y = j) ∨ (x = j ∧ y = i) := by
  have mem {t : Vertex} (ht : m.testBit t.val = true) : x = t ∨ y = t := by
    have e := incl h _ ht
    simpa only [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,Stars.at_bit,
      decide_eq_true_eq,Fin.val_inj] using e
  rcases mem hi with hx|hy <;> rcases mem hj with hz|hw
  · exact (ij (hx.symm.trans hz)).elim
  · exact .inl ⟨hx,hw⟩
  · exact .inr ⟨hz,hy⟩
  · exact (ij (hy.symm.trans hw)).elim

theorem inspect_ok (hq : layout q = true) (free : Vacant q 20) (h : inspect dst q z k a b = true) :
    Pair dst q a b := by
  intro i j ij c best cap
  let m := Nat.land (parent q a) (parent q b)
  have mem {t} (ta : edge q t a = true) (tb : edge q t b = true) :
      m.testBit t.val = true := by
    simp only [m,Nat.land_eq,Nat.testBit_and,parent_adj hq,edge_sym q a t,edge_sym q b t,ta,tb]
    rfl
  have hi := mem c.2.1 c.2.2.2.1
  have hj := mem c.2.2.1 c.2.2.2.2
  have ne := Sharing.distinct ij
  have cnt : 2 ≤ population m := by
    have sub : ({i,j} : Finset Vertex) ⊆ Stars.marked m := by
      intro t ht
      rcases mem_insert.mp ht with h|h
      · exact h.symm ▸ Stars.marked_mem.mpr hi
      · exact (mem_singleton.mp h).symm ▸ Stars.marked_mem.mpr hj
    rw [Stars.pop_marked]
    exact (show ({i,j} : Finset Vertex).card=2 by simp [ne]).symm.trans_le (card_le_card sub)
  rw [inspect,Sym.forced] at h
  have t := (Bool.or_eq_true_iff.mp h).resolve_left (fun h => (Nat.blt_eq.mp h).not_ge cnt)
  rw [Sym.forced] at t
  obtain ⟨mask,ok⟩ := Bool.and_eq_true_iff.mp t
  rcases two mask hi hj ne with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y] at ok
    have live : testEdge (parent q) i j = true :=
      (bit_iff _ _).trans ((parent_adj hq _ _).trans ij)
    have ticket := (Bool.or_eq_true_iff.mp ok).resolve_left (by rw [live];decide)
    exact Stars.attempt_ok hq free (by decide) ticket (.inl best) cap
  · rw [x,y] at ok
    have live : testEdge (parent q) j i = true :=
      (bit_iff _ _).trans ((parent_adj hq _ _).trans ((edge_sym _ _ _).trans ij))
    have ticket := (Bool.or_eq_true_iff.mp ok).resolve_left (by rw [live];decide)
    rw [Stars.swapped] at best cap ⊢
    exact Stars.attempt_ok hq free (by decide) ticket (.inr best) cap

end T22.Split.LowRank.Narrow
#print axioms T22.Split.LowRank.Narrow.inspect_ok
