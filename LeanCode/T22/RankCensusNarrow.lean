import T22.RankCensusEdge

/-! Three named fours and two named sevens force both markers into
the triple. Check three pair intersections in place of the full link
and keep the destination bank and the old tapes for all other cases. -/
noncomputable section
namespace T22.Split.LowRank.Narrow
open CAP CAP.Enum Rank.Labels Layers Finset
open Stars (parent_adj)

def gate (dst : Flat) (q z : ℕ) (x y w c d : Vertex) :=
  let m := parent q
  (x != y) && (x != w) && (y != w) && (c != d) &&
    Nat.beq (population (m x)) 4 && Nat.beq (population (m y)) 4 &&
    Nat.beq (population (m w)) 4 &&
    Nat.beq (population (m c)) 7 && Nat.beq (population (m d)) 7 &&
    inspect dst q z 0 x y && inspect dst q z 1 x w && inspect dst q z 2 y w

def run (dst : Flat) (q z : ℕ) :=
  Nat.beq (parent q (vertex 20)) 0 &&
  gate dst q z (vertex (val z 0)) (vertex (val z 1)) (vertex (val z 2))
    (vertex (val z 3)) (vertex (val z 4))

variable {q z n lo hi : ℕ} {dst a b : Flat} {x y w c d : Vertex}

theorem gate_ok (hq : layout q = true) (free : Vacant q 20)
    (h : gate dst q z x y w c d = true) :
    Three.Covers 20 q (Boost.Target 21 dst) := by
  simp only [gate,Bool.and_eq_true,bne_iff_ne,Nat.beq_eq,pop_degree,parent_eq hq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨xy,xw⟩,yw⟩,cd⟩,dx⟩,dy⟩,dw⟩,dc⟩,dd⟩,p⟩,r⟩,s⟩ := h
  let S : Finset Vertex := {x,y,w}
  have three : S.card = 3 := by simp [S,xy,xw,yw]
  have sel : Stars.Selected (edge q) S := by
    intro t ht
    simp only [S,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact dx
    · exact dy
    · exact dw
  have two : 2 ≤ sevens (edge q) := PairSkip.at_least_two _ cd dc dd
  have pxy := inspect_ok hq free p
  have pxw := inspect_ok hq free r
  have pyw := inspect_ok hq free s
  have at_pair {i j : Vertex} (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) : Pair dst q i j := by
    simp only [S,mem_insert,mem_singleton] at hi hj
    rcases hi with a|a|a <;> rcases hj with b|b|b <;> rw [a,b] at ne ⊢
    · contradiction
    · exact pxy
    · exact pxw
    · exact pxy.flip
    · contradiction
    · exact pyw
    · exact pxw.flip
    · exact pyw.flip
    · contradiction
  have f : 3 ≤ fours (edge q) := three.symm.trans_le sel.bound
  refine ⟨free,f,?_⟩
  intro pair i j k l ij corn _ best cap
  by_cases valid : JointLimit 3 21 (Layers.star (edge q) 20 i j)
  · by_cases low : ∀ t, (hood (Layers.star (edge q) 20 i j) t).card ≤ 7
    · have bound := Boost.pressure (by decide) free pair ij corn low valid le_rfl two
      have left : k ∈ S := by
        by_contra hz
        have := sel.extra hz
        have := four_flag_le (edge q) l
        omega
      have right : l ∈ S := by
        by_contra hz
        have := sel.extra hz
        have := four_flag_le (edge q) k
        omega
      obtain ⟨t,e,mem⟩ := at_pair left right corn.1 i j ij corn best cap
      exact ⟨t,e,.inl (.inl mem)⟩
    · obtain ⟨t,e,mem⟩ := Refined.impossible (dst:=dst) free (by decide) ij low
      exact ⟨t,e,.inl mem⟩
  · exact Boost.refuse free (by decide) ij valid

theorem run_ok (hq : layout q = true) (h : run dst q z = true) :
    Three.Covers 20 q (Boost.Target 21 dst) :=
  let ⟨zero,gate⟩ := Bool.and_eq_true_iff.mp h
  have free : Vacant q 20 := fun j =>
    (edge_sym q _ _).trans ((parent_adj hq _ _).symm.trans (by rw [Nat.beq_eq.mp zero];simp))
  gate_ok hq free gate

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List ℕ → Bool
  | lo,hi,[] => Nat.beq lo hi
  | lo,hi,z::xs =>
    (if Nat.beq (Nat.land z 3) 3 then Nat.beq n 20 &&
       frcN (a.row lo) fun q => frcN (Nat.shiftRight z 2) (run b q)
     else Shift.test a b n lo (Nat.succ lo) [z]) &&
      test a b n (Nat.succ lo) hi xs

theorem check {xs : List ℕ} (hn : n < 22) (ok : test a b n lo hi xs = true) :
    Shift.Range a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    refine Shift.Range.join ?_ (ih t)
    split at h
    · obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp h
      have ew := Nat.beq_eq.mp e
      subst n
      rw [Sym.forced,Sym.forced] at h
      intro next j jl ju cap lim
      have e : j = lo := by omega
      subst j
      have opened := run_ok (decorated_layout (a.key lo)) h
      exact Strict.Tree.go hn _ (.inr opened)
        (fun q hq c m => next q ((hq.resolve_right (fun bad => bad m)).resolve_right
          (fun bad => bad c)) c m)
    · exact Shift.check hn h

end T22.Split.LowRank.Narrow
#print axioms T22.Split.LowRank.Narrow.check
