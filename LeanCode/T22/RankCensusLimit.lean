import T22.SplitJointWindow
import T22.SymSplitPage

/-! A cyclic split gives a new neighbour to either marker. Reject
either marker of degree seven directly in the parent. A separate
test bounds the joint count when the next mesh is close to the cap.
These tests do not change which contraction has priority. -/
noncomputable section
namespace T22.Split.LowRank
open Finset CAP CAP.Enum Rank.Labels Layers

def Eligible (B n : ℕ) (G : AdjTable) :=
  Restrict.Bounds 3 0 n G ∧ JointLimit B n G

def Target (B n : ℕ) (dst : Flat) (t : Graph) :=
  t ∈ dst.list ∨ ¬ Eligible B n (edge t)

variable {B n q s r : ℕ} {i : Vertex} {R : Ring} {b : Flat}

theorem graph_split (free : Vacant q n) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hr : r < R.d) :
    edge (Refined.code (newEdge q n i R s r)) = newEdge q n i R s r := by
  refine Refined.represented ?_ (newEdge_sym _ _ _ _ _ _)
  intro a
  by_cases h : a.val = n
  · have hv : a = vertex n := Fin.ext (h.trans (Nat.mod_eq_of_lt hn).symm)
    have ne : a ≠ i := fun e => hi.ne ((congrArg Fin.val e.symm).trans h)
    have eq := (ring_pos hc a).2
    rw [(ring_pos hc a).1,show edge q i a = false from hv.symm ▸ free i] at eq
    have ge : R.d ≤ pos R a := le_of_not_gt fun lt => by
      rw [Nat.blt_eq.mpr lt] at eq
      contradiction
    have f : Nat.ble (pos R a) r = false :=
      Bool.eq_false_iff.mpr fun t => (hr.trans_le ge).not_ge (Nat.ble_eq.mp t)
    simp [newEdge,h,ne,f]
  · simp [newEdge,h,edge]

theorem raise_marker (L : SliceArc q n i R s r) (hq : layout q = true)
    {k : ℕ} (side : k = s ∨ k = r)
    (high : Nat.ble 7 (population (parent q (R.order.fn (vertex k)))) = true) :
    ¬ Eligible B (n+1) (newEdge q n i R s r) := by
  intro h
  have lim := Refined.lowerSeven h.1 (R.order.fn (vertex k))
  rw [(L.mark k side).2.2] at lim
  rw [Nat.ble_eq,pop_degree,parent_eq hq] at high
  omega

theorem impossible (free : Vacant q n) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hr : r < R.d)
    (bad : ¬ Eligible B (n+1) (newEdge q n i R s r)) :
    ∃ t, Same (newEdge q n i R s r) (edge t) ∧ Target B (n+1) b t :=
  let g := newEdge q n i R s r
  have eq : edge (Refined.code g) = g := graph_split free hn hi hc hr
  ⟨Refined.code g,⟨Equiv.refl _,by rw [eq];exact fun _ _ => rfl⟩,
    Or.inr fun h => bad (eq ▸ h : Eligible B (n+1) g)⟩

def seven (m : Table) := Terminal.sumNat
  (fun j => (Nat.beq (population (m (vertex j))) 7).toNat) 22

theorem seven_sound (m : Table) : seven m = sevens (Word m) := by
  have h (i : Vertex) : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have e : (∑ i, sevenFlag (Word m) i) = sevens (Word m) := by
    simp only [sevenFlag,sevens,sum_boole,Nat.cast_id]
  rw [seven,Terminal.sumNat_eq,← e]
  exact sum_congr rfl fun i _ => by
    rw [h,pop_degree,sevenFlag]
    split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

def over (B n : ℕ) (m : Table) :=
  frcN (Nat.add (fourCount m) n) fun t =>
  Nat.blt 25 t || (Nat.ble 24 t && Nat.blt (Nat.add 22 B) (Nat.add t (seven m)))

theorem over_sound {m : Table} (ok : over B n m = true) : ¬ Eligible B n (Word m) := by
  intro h
  simp only [over,Sym.forced,fourCount_sound,seven_sound,Nat.add_eq,
    Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  have f := h.1.few
  rcases ok with t | ⟨u,v⟩
  · omega
  · have l := h.2 u
    unfold joint at l
    omega
end T22.Split.LowRank
#print axioms T22.Split.LowRank.raise_marker
#print axioms T22.Split.LowRank.over_sound
