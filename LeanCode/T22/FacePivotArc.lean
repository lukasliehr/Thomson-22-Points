import T22.FacePivotGate

/-! Compute the valences of the two split endpoints and the two markers
directly from the cyclic link in the smaller graph. -/
noncomputable section
open Finset T22.Rank.Labels CAP.Enum
namespace T22.Split.Layers

def Vacant (q n : ℕ) : Prop := ∀ j, edge q j (vertex n) = false

theorem Prefix.vacant {q n : ℕ} {G : AdjTable} (h : Prefix n q)
    (hn : n < 22) (size : (support G).card = n) (same : Same (edge q) G) :
    Vacant q n :=
  let ⟨_p,ep⟩ := same
  fun j => Bool.eq_false_iff.mpr fun e =>
    have t := mem_support.mpr (show ∃ k, edge q (vertex n) k = true from ⟨j,(edge_sym q _ _).trans e⟩)
    have lt := (h.positions hn size ep _).mp ((matches_support ep _).mp t)
    lt.ne (Nat.mod_eq_of_lt hn)

structure SliceArc (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) : Prop where
  free : Vacant q n
  hn : n < 22
  hi : i.val < n
  hc : cycles q n i R = true
  hs : s+2 ≤ r
  hr : r < R.d

namespace SliceArc
variable {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ} (L : SliceArc q n i R s r)
include L

theorem valid : R.order.valid = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp L.hc).1).1).1).1

theorem size : R.d < 22 :=
  (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp L.hc).1).1).2).trans L.hn

theorem fresh : (vertex n).val = n := Nat.mod_eq_of_lt L.hn

theorem link (j) : edge q i j = true ↔ pos R j < R.d :=
  by rw [(ring_pos L.hc j).2,(ring_pos L.hc j).1,Nat.blt_eq]

theorem away {j} (z : pos R j < R.d) : j ≠ i ∧ j.val ≠ n :=
  have t := (L.link j).mpr z
  ⟨fun e => by rw [e] at t;simp [edge] at t,
    fun e => by rw [show j = vertex n from Fin.ext (e.trans L.fresh.symm),L.free] at t;contradiction⟩

theorem position {t : ℕ} (h : t < R.d) : pos R (R.order.fn (vertex t)) = t :=
  (congrArg Fin.val ((R.order.perm L.valid).symm_apply_apply (vertex t))).trans
    (Nat.mod_eq_of_lt (h.trans L.size))

theorem card {S : Finset Vertex} {J : Finset ℕ}
    (mem : ∀ j, j ∈ S ↔ pos R j ∈ J) (small : ∀ t ∈ J, t < R.d) :
    S.card = J.card :=
  card_bij (fun j _ => pos R j) (fun j h => (mem j).mp h)
    (fun _ _ _ _ e => (R.order.perm L.valid).symm.injective (Fin.ext e))
    fun t ht =>
      have e := L.position (small t ht)
      ⟨_,(mem _).mpr (e.symm ▸ ht),e⟩

theorem active : newEdge q n i R s r (vertex n) i = true := by
  simp [newEdge,L.fresh]

theorem near_card :
    (hood (newEdge q n i R s r) (vertex n)).card + s = r + 2 := by
  have hs := L.hs
  have hr := L.hr
  have eq : ((hood (newEdge q n i R s r) (vertex n)).erase i).card = (Icc s r).card :=
    L.card (fun j => by
      rw [mem_erase,hood_mem,mem_Icc]
      simp only [newEdge,L.fresh,beq_self_eq_true,if_true,Bool.or_eq_true,beq_iff_eq,
        Bool.and_eq_true,Nat.ble_eq]
      exact ⟨fun e => e.2.resolve_left e.1,
        fun e => ⟨(L.away (e.2.trans_lt hr)).1,.inr e⟩⟩)
      (fun _ h => (mem_Icc.mp h).2.trans_lt hr)
  rw [card_erase_of_mem (hood_mem.mpr L.active),Nat.card_Icc] at eq
  omega

theorem far_card :
    (hood (newEdge q n i R s r) i).card + r = R.d + s + 2 := by
  have hs := L.hs
  have hr := L.hr
  have mem (j : Vertex) :
      j ∈ (hood (newEdge q n i R s r) i).erase (vertex n) ↔
        pos R j ∈ Ico 0 (s+1) ∪ Ico r R.d := by
    rw [mem_erase,hood_mem,mem_union,mem_Ico,mem_Ico]
    have near : j = vertex n ↔ j.val = n := by rw [← Fin.val_inj,L.fresh]
    by_cases e : j.val = n
    · have he : ¬ pos R j < R.d := fun h => (L.away h).2 e
      rw [ne_eq,near];omega
    simp only [ne_eq,near,newEdge,beq_iff_eq,L.hi.ne,e,if_false,Bool.and_eq_true,L.link,
      Bool.not_eq_true',beq_self_eq_true,Bool.true_and,Bool.or_eq_false_iff]
    have hj : (j == i && (Nat.blt s (pos R i) && Nat.blt (pos R i) r)) = false := by
      by_cases ji : j = i
      · rw [ji]
        have he : ¬ pos R i < R.d := fun h => (L.away h).1 rfl
        simp [Bool.eq_false_iff,Nat.blt_eq];omega
      simp [ji]
    simp only [hj,and_true,Bool.eq_false_iff,ne_eq,Bool.and_eq_true,Nat.blt_eq]
    simp only [not_false_eq_true,true_and]
    omega
  have lt (t : ℕ) (h : t ∈ Ico 0 (s+1) ∪ Ico r R.d) : t < R.d :=
    by simp only [mem_union,mem_Ico] at h;omega
  have eq := L.card mem lt
  have dis : Disjoint (Ico 0 (s+1)) (Ico r R.d) :=
    disjoint_left.mpr fun _ a b => by have := (mem_Ico.mp a).2;have := (mem_Ico.mp b).1;omega
  have t := (newEdge_sym q n i R s r i _).trans L.active
  rw [card_erase_of_mem (hood_mem.mpr t),card_union_of_disjoint dis,Nat.card_Ico,Nat.card_Ico] at eq
  omega

theorem mark (t : ℕ) (e : t=s ∨ t=r) :
    let j := R.order.fn (vertex t)
    newEdge q n i R s r i j = true ∧ newEdge q n i R s r (vertex n) j = true ∧
    (hood (newEdge q n i R s r) j).card = (hood (edge q) j).card + 1 := by
  have hs := L.hs
  have hr := L.hr
  let j := R.order.fn (vertex t)
  have eq : pos R j = t := L.position (by omega)
  have lt : pos R j < R.d := by omega
  have z := L.away lt
  have no : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) = false :=
    by simp [Bool.eq_false_iff,Nat.blt_eq];omega
  have yes : (Nat.ble s (pos R j) && Nat.ble (pos R j) r) = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr (by omega),Nat.ble_eq.mpr (by omega)⟩
  have hi : newEdge q n i R s r i j = true :=
    by simp [newEdge,L.hi.ne,z.2,(L.link _).mpr lt,no,z.1]
  have hn : newEdge q n i R s r (vertex n) j = true :=
    by simp [newEdge,L.fresh,yes]
  have hhood : hood (newEdge q n i R s r) j = insert (vertex n) (hood (edge q) j) := by
    ext k
    rw [hood_mem,mem_insert,hood_mem]
    by_cases e : k.val = n
    · have ek : k = vertex n := Fin.ext (e.trans L.fresh.symm)
      rw [ek,newEdge_sym,hn];simp
    · have ek : k ≠ vertex n := fun ex => e ((congrArg Fin.val ex).trans L.fresh)
      simp [newEdge,z.2,e,z.1,no,ek]
  exact ⟨hi,hn,by rw [hhood,card_insert_of_notMem (by rw [hood_mem,L.free];decide)]⟩

end SliceArc
end T22.Split.Layers
