import T22.FacePivotTransport
import T22.SplitBill

/-! A constant-time gate once the degree-four count of the parent is
available. No destination graph or permutation is supplied to this filter. -/
noncomputable section
open Finset T22.Rank.Labels
namespace T22.Split.Layers

def fourCount (m : Table) := Terminal.sumNat
  (fun i => (Nat.beq (population (m (vertex i))) 4).toNat) 22

theorem fourCount_sound (m : Table) : fourCount m = fours (Word m) :=
  have h (i : Vertex) : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  by
    rw [fourCount,Terminal.sumNat_eq,← flags]
    exact sum_congr rfl fun i _ => by rw [h,pop_degree,isFour];split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

def inverseGate (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  sweepPivot (fourCount (parent q)) n (activeRows q n i R s r) i (vertex n)
    (R.order.fn (vertex s)) (R.order.fn (vertex r))

theorem inverseGate_ok {q n : ℕ} {i : Vertex} {R : Ring} {s r : ℕ}
    (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (h : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n)) :
    inverseGate q n i R s r = true :=
  have pivot : Pivot (fourCount (parent q)) n (Word (activeRows q n i R s r)) i (vertex n) :=
    by rw [fourCount_sound,parent_eq hq,rows_ok hq hn hi hc hp hs hr];exact h
  passes_pivot pivot

end T22.Split.Layers
#print axioms T22.Split.Layers.inverseGate_ok
#print axioms T22.Split.Layers.Contractible.selected_pivot
#print axioms T22.Split.Layers.Contractible.pivot
