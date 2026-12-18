import T22.FacePivotArc

/-! A necessary condition on the two cut positions and the parent alone.
The four-count and parent masks can be shared over all choices. -/
noncomputable section
open Finset T22.Rank.Labels
namespace T22.Split.Layers

def frontFour (m : Table) (j : Vertex) := (Nat.beq (population (m j)) 4).toNat

def sourceGate (count n : ℕ) (m : Table) (R : Ring) (s r : ℕ) :=
  (Nat.blt count 3 || Nat.beq (Nat.add s 2) r || Nat.beq (Nat.add R.d s) (Nat.add r 2)) &&
  (Nat.ble (Nat.add count n) 24 ||
    Nat.ble (Nat.add count n) (Nat.add (Nat.add 24 (frontFour m (R.order.fn (vertex s))))
      (frontFour m (R.order.fn (vertex r)))))

theorem frontFour_eq (m : Table) (i : Vertex) : frontFour m i = isFour (Word m) i :=
  by rw [frontFour,pop_degree,isFour];split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

variable {q n count s r : ℕ} {i : Vertex} {R : Ring}

theorem SliceArc.gate (L : SliceArc q n i R s r)
    (h : Pivot count n (newEdge q n i R s r) i (vertex n)) :
    (3 ≤ count → s+2=r ∨ R.d+s=r+2) ∧
    count+n ≤ 24 + isFour (edge q) (R.order.fn (vertex s)) +
      isFour (edge q) (R.order.fn (vertex r)) := by
  have hs := L.hs
  have hr := L.hr
  have a := L.mark s (.inl rfl)
  have b := L.mark r (.inr rfl)
  have ne : R.order.fn (vertex s) ≠ R.order.fn (vertex r) :=
    fun e => by
      have eq := congrArg (pos R) e
      rw [L.position (by omega : s < R.d),L.position hr] at eq
      omega
  have bound := h.markers _ _ ⟨ne,a.1,a.2.1,b.1,b.2.1⟩
  refine ⟨fun three => ?_, ?_⟩
  · have := L.near_card
    have := L.far_card
    have := h.endpoint three
    omega
  · unfold five at bound
    rw [a.2.2,b.2.2] at bound
    unfold isFour
    split_ifs at * <;> omega

theorem sourceGate_ok (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hs : s+2 ≤ r) (hr : r < R.d)
    (free : Vacant q n)
    (h : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n)) :
    sourceGate (fourCount (parent q)) n (parent q) R s r = true :=
  have t := SliceArc.gate ⟨free,hn,hi,hc,hs,hr⟩ h
  by
    simp only [sourceGate,fourCount_sound,frontFour_eq,parent_eq hq,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,
      Bool.and_eq_true_iff,Bool.or_eq_true_iff,Nat.add_eq]
    exact ⟨(lt_or_ge _ 3).elim (fun e => .inl (.inl e)) (fun e => (t.1 e).imp_left Or.inr),.inr t.2⟩

end T22.Split.Layers
#print axioms T22.Split.Layers.sourceGate_ok
