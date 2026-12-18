import T22.RankCensusRapid

/-! On the last step, a split along a link of length at most five
adds a degree-four vertex. If the parent has exactly two fours,
there must be at least one marked four for each already present
seven, up to the maximum possible two. Thus a complete cyclic
sweep can be skipped by testing two bits in the parent. -/
noncomputable section
namespace T22.Split.LowRank.Sparse
open CAP CAP.Enum Rank.Labels Layers Finset
open Fast (flag four_eq seven_eq)

def Few (H : AdjTable) (i : Vertex) :=
  ∀ a b, a ≠ b → H i a = true → H i b = true →
    isFour H a + isFour H b ≤ 1 ∧ isFour H a + isFour H b < sevens H

structure Twins (H : AdjTable) (x y : Vertex) : Prop where
  count : fours H = 2
  diff : x ≠ y
  left : (hood H x).card = 4
  right : (hood H y).card = 4

variable {x y i : Vertex} {q s r : ℕ} {R : Ring}

theorem Twins.which {H : AdjTable} (p : Twins H x y) {j : Vertex}
    (hj : (hood H j).card = 4) : j = x ∨ j = y := by
  have eq : ({x,y} : Finset Vertex) = univ.filter (fun k => (hood H k).card = 4) := by
    apply eq_of_subset_of_card_le
    · intro k hk
      rcases mem_insert.mp hk with t|t
      · exact mem_filter.mpr ⟨mem_univ _,t.symm ▸ p.left⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_singleton.mp t).symm ▸ p.right⟩
    · change fours H ≤ _
      simp [p.count,p.diff]
  have t : j ∈ ({x,y} : Finset Vertex) := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,hj⟩
  simpa using t

def off (q high : ℕ) (x y i : Vertex) :=
  frcN (parent q i) fun w =>
    if Nat.ble 2 high then Nat.beq (Nat.land (bit w x.val) (bit w y.val)) 0
    else Nat.beq (Nat.lor (bit w x.val) (bit w y.val)) 0

theorem off_sound (p : Twins (edge q) x y) (hq : layout q = true)
    (pos : 1 ≤ sevens (edge q))
    (h : off q (sevens (edge q)) x y i = true) : Few (edge q) i := by
  have val (z : Vertex) : bit (parent q i) z.val = (edge q i z).toNat := by
    rw [bit_of_test]
    exact congrArg Bool.toNat (congrFun (congrFun (parent_eq hq) i) z)
  rw [off,Sym.forced,val,val] at h
  have dis : ¬(edge q i x = true ∧ edge q i y = true) := by
    rintro ⟨hx,hy⟩
    rw [hx,hy] at h
    split at h <;> contradiction
  have heavy : (edge q i x = true ∨ edge q i y = true) → 2 ≤ sevens (edge q) := by
    intro live
    split at h
    · exact Nat.ble_eq.mp (by assumption)
    · rcases live with hx|hy
      · rw [hx] at h
        cases edge q i y <;> simp_all
      · rw [hy] at h
        cases edge q i x <;> simp_all
  intro a b ab ia ib
  have one {j} (adj : edge q i j = true) (f : (hood (edge q) j).card = 4) :
      2 ≤ sevens (edge q) :=
    heavy ((p.which f).imp (fun u : j = x => u ▸ adj) (fun u : j = y => u ▸ adj))
  have notboth (fa : (hood (edge q) a).card = 4) (fb : (hood (edge q) b).card = 4) : False := by
    rcases p.which fa with h|h <;> rcases p.which fb with k|k
    · exact ab (h.trans k.symm)
    · exact dis ⟨h ▸ ia,k ▸ ib⟩
    · exact dis ⟨k ▸ ib,h ▸ ia⟩
    · exact ab (h.trans k.symm)
  unfold isFour
  split_ifs with aa bb
  · exact False.elim (notboth aa bb)
  · have := one ia aa
    omega
  · have := one ib (by assumption)
    omega
  · omega

theorem flag_four (G : AdjTable) (j : Vertex) :
    flag 4 (hood G j).card = isFour G j := by
  unfold flag isFour
  split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

theorem no_split (L : SliceArc q 21 i R s r) (hd : R.d < 6)
    (legal : ¬ (s=0 ∧ r+1=R.d)) (count : fours (edge q) = 2)
    (few : Few (edge q) i) : ¬ Eligible 3 22 (newEdge q 21 i R s r) := by
  intro ok
  have hs := L.hs
  have hr := L.hr
  have ha := L.mark s (.inl rfl)
  have hb := L.mark r (.inr rfl)
  have ab : R.order.fn (vertex s) ≠ R.order.fn (vertex r) := by
    intro h
    have t := congrArg (pos R) h
    rw [L.position (by omega : s < R.d),L.position hr] at t
    omega
  have upper := few _ _ ab
    ((L.link _).mpr ((L.position (by omega : s < R.d)).trans_lt (by omega)))
    ((L.link _).mpr ((L.position hr).trans_lt hr))
  have gain : flag 4 (R.d + s + 2 - r) + flag 4 (r + 2 - s) = flag 4 R.d + 1 := by
    have e : (R.d+s+2-r = 4 ∧ r+2-s = R.d) ∨ (R.d+s+2-r = R.d ∧ r+2-s = 4) := by omega
    rcases e with e|e
    · rw [e.1,e.2,show flag 4 4 = 1 from rfl,add_comm]
    · rw [e.1,e.2,show flag 4 4 = 1 from rfl]
  have z := change L (flag 4)
  rw [←four_eq,←four_eq,flag_four,flag_four,count,show flag 4 0 = 0 from rfl] at z
  have hi (k : ℕ) (h : k < 7) : flag 7 k = 0 :=
    by rw [flag,Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h.ne)];rfl
  have lim := Refined.lowerSeven ok.1
  have ma := lim (R.order.fn (vertex s))
  have mb := lim (R.order.fn (vertex r))
  rw [ha.2.2] at ma
  rw [hb.2.2] at mb
  have t := change L (flag 7)
  rw [←seven_eq,←seven_eq,hi _ (by omega : R.d < 7),hi _ (by decide : 0 < 7),
    hi _ (show (hood (edge q) (R.order.fn (vertex s))).card < 7 by omega),
    hi _ (show (hood (edge q) (R.order.fn (vertex r))).card < 7 by omega)] at t
  have j := ok.2 (by omega)
  unfold joint at j
  omega

end T22.Split.LowRank.Sparse
#print axioms T22.Split.LowRank.Sparse.no_split
#print axioms T22.Split.LowRank.Sparse.off_sound
