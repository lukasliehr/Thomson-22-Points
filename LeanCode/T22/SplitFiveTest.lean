import T22.SplitOrbitShort

/-! For children without fours, a better degree-five contraction
often suffices. Two exclusive labels cover all exclusive neighbors
of the proposed smaller endpoint. The two corresponding rows are
unioned before testing the opposite endpoint. -/
noncomputable section
namespace T22.Split.Five
open Layers Rank.Labels CAP

def clear (m : Table) (x y a b w z : Vertex) :=
  testEdge m x y &&
    included (m x) (Nat.lor (Nat.shiftLeft 1 y.val)
      (Nat.lor (triangle a b w) (Nat.shiftLeft 1 z.val))) &&
    included (Nat.land (Nat.lor (m w) (m z)) (m y)) (triangle x a b)

variable {m : Table} {x y a b w z : Vertex}

theorem clear_ok (h : clear m x y a b w z = true)
    (hx : Corners (Word m) x y a b) : Mesh.Good (Word m) x y :=
  let ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  let ⟨adj,h₂⟩ := Bool.and_eq_true_iff.mp h₀
  ⟨(bit_iff _ _).symm.trans adj,fun i j iy jx xi yi xj yj =>
    have wide : ((1 <<< y.val) ||| (triangle a b w ||| (1 <<< z.val))).testBit i.val = true :=
      incl h₂ _ xi
    have ne {s t : Vertex} (p : Word m s t = true) {k} (q : Word m s k = false) : t ≠ k :=
      fun e => Bool.false_ne_true (q.symm.trans (e ▸ p))
    have eq : w = i ∨ z = i := by
      have rest := (Bool.or_eq_true_iff.mp ((Nat.testBit_or _ _ _).symm.trans wide)).resolve_left
        (fun e => iy.symm (Fin.ext (by simpa only [Nat.one_shiftLeft,Nat.testBit_two_pow,
          decide_eq_true_eq] using e)))
      rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or _ _ _).symm.trans rest) with l|r
      · exact .inl (((triangle_mem _ _ _ _).mp l).resolve_left (ne hx.2.2.1 yi)
          |>.resolve_left (ne hx.2.2.2.2 yi))
      · exact .inr (Fin.ext (by simpa only [Nat.one_shiftLeft,Nat.testBit_two_pow,
          decide_eq_true_eq] using r))
    Bool.eq_false_iff.mpr fun ij =>
      have union : (m w ||| m z).testBit j.val = true :=
        (Nat.testBit_or _ _ _).trans (Bool.or_eq_true_iff.mpr (eq.imp
          (fun e : w = i => e.symm ▸ ij) (fun e : z = i => e.symm ▸ ij)))
      have narrow : (triangle x a b).testBit j.val = true :=
        incl h₁ _ ((Nat.testBit_and _ _ _).trans (Bool.and_eq_true_iff.mpr ⟨union,yj⟩))
      ((triangle_mem _ _ _ _).mp narrow).elim jx.symm
        (fun h => h.elim (ne hx.2.1 xj) (ne hx.2.2.2.1 xj))⟩

def probe (m : Table) (i k a b x y c d w z : Vertex) :=
  corners m i k a b && corners m x y c d && clear m x y c d w z &&
    Nat.blt (cost m x y c d) (cost m i k a b)

theorem probe_ok {i k c d : Vertex} (h : probe m i k a b x y c d w z = true) :
    ¬ Best (Word m) i k :=
  let ⟨rest,smaller⟩ := Bool.and_eq_true_iff.mp h
  let ⟨cornersBoth,square⟩ := Bool.and_eq_true_iff.mp rest
  let ⟨r,s⟩ := Bool.and_eq_true_iff.mp cornersBoth
  have le : rank (Word m) x y c d < rank (Word m) i k a b :=
    by simpa only [Layers.cost_eq] using Nat.blt_eq.mp smaller
  fun f => le.not_ge (f _ _ (corners_ok r) _ _ _ _ (clear_ok square (corners_ok s)) (corners_ok s))

def detect (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :=
  probe (activeRows q n i R s r) i (vertex n) (R.order.fn (vertex s))
    (R.order.fn (vertex r)) (vertex (val w 0)) (vertex (val w 1))
    (vertex (val w 2)) (vertex (val w 3)) (vertex (val w 4)) (vertex (val w 5))

def key (R : Ring) (s r : ℕ) := Nat.shiftRight (tag R s r) 16
def pointer (R : Ring) (s r : ℕ) := Nat.land (tag R s r) 65535

def admit (count : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  if Nat.beq (key R s r) 500 then
    use (payload R (pointer R s r)) (detect q n i R s r)
  else Orbits.admit count b q n i R s r

variable {b : Flat} {q n count : ℕ} {i : Vertex} {R : Ring} {s r : ℕ} {p : Equiv.Perm Vertex}

theorem skip (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (cap : Layers.Budget (newEdge q n i R s r) (n+1))
    (pv : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n))
    (hv : Vacant q n)
    (ok : admit (fourCount (parent q)) b q n i R s r = true) :
    ∃ g ∈ b.list, Same (newEdge q n i R s r) (edge g) := by
  unfold admit at ok
  split at ok
  · rw [use_eq] at ok
    unfold detect at ok
    exact False.elim (probe_ok ok ((rows_ok hq hn hi hc hp hs hr).symm ▸ best))
  · exact Orbits.skip hq hn hi hc hp hs hr best cap pv hv ok

theorem same (h : Short.Agrees R p) (hs : s < R.d) (hr : r < R.d) :
    admit count b q n i (Short.extend R p) s r = admit count b q n i R s r := by
  simp only [admit,key,pointer,Short.tag_ext,Short.payload_ext,use_eq,detect,Short.actual,
    Short.head_eq h hs,Short.head_eq h hr,ShortOrbit.same h hs hr]

end T22.Split.Five
#print axioms T22.Split.Five.skip
