import T22.FacePivot

noncomputable section
open Finset T22.Rank.Labels
open scoped Classical
namespace T22.Split.Layers

def five (H : AdjTable) (i : Vertex) : ℕ := if (hood H i).card = 5 then 1 else 0

/-- Count constraints on just the pivot, fresh vertex and two markers.
The count is taken in the smaller graph. The four degrees are measured
in the larger graph. -/
structure Pivot (count n : ℕ) (H : AdjTable) (x y : Vertex) : Prop where
  endpoint : 3 ≤ count → (hood H x).card = 4 ∨ (hood H y).card = 4
  markers (a b : Vertex) : Corners H x y a b → count+n ≤ 24+five H a+five H b

variable {G H : AdjTable} {x y a b u v : Vertex} {p : Equiv.Perm Vertex} {count n : ℕ}

theorem Pivot.swap (h : Pivot count n H x y) : Pivot count n H y x :=
  ⟨fun e => (h.endpoint e).symm,fun i j z =>
    h.markers i j ⟨z.1,z.2.2.1,z.2.1,z.2.2.2.2,z.2.2.2.1⟩⟩

theorem Pivot.move (ep : ∀ i j, H i j = G (p i) (p j)) (h : Pivot count n G (p x) (p y)) :
    Pivot count n H x y :=
  ⟨fun e => by simpa only [degree_rename ep] using h.endpoint e,
    fun i j z => by simpa only [five,degree_rename ep] using h.markers _ _ (transfer_corners ep z)⟩

theorem Contractible.pivot (c : Contractible G x y a b)
    (best : Best G x y) (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (cap : Budget G (n+1)) (small : n < 22) :
    Pivot (fours (merge G x y)) n G x y :=
  have eq {i : Vertex} (h : i = a ∨ i = b) : isFour (merge G x y) i = five G i :=
    have ⟨ix,iy,_,_⟩ := c.marker h
    have row := c.row_size ix iy
    by rw [if_pos h] at row; unfold isFour five; split_ifs <;> omega
  have cost := c.markers_required best m sup sep hn cap small
  have base : fours (merge G x y) + n ≤ 24+five G a+five G b :=
    by simpa only [eq (Or.inl rfl : a=a ∨ a=b),eq (Or.inr rfl : b=a ∨ b=b)] using cost
  ⟨c.four_required best m sup sep hn cap.1,fun i j h =>
    have hi := (c.common i).mp ⟨h.2.1,h.2.2.1⟩
    have hj := (c.common j).mp h.2.2.2
    hi.elim
      (fun ia => hj.elim (fun ja => (h.1 (ia.trans ja.symm)).elim) (fun jb => by rw [ia,jb];exact base))
      (fun ib => hj.elim (fun ja => by rw [ib,ja];omega) (fun jb => (h.1 (ib.trans jb.symm)).elim))⟩

def popFive (m : Table) (i : Vertex) := (Nat.beq (population (m i)) 5).toNat
def sweepPivot (count n : ℕ) (m : Table) (x y a b : Vertex) :=
  (Nat.blt count 3 || Nat.beq (population (m x)) 4 || Nat.beq (population (m y)) 4) &&
  (Nat.ble (Nat.add count n) 24 || (!corners m x y a b ||
    Nat.ble (Nat.add count n) (Nat.add (Nat.add 24 (popFive m a)) (popFive m b))))

theorem popFive_eq (m : Table) (i : Vertex) : popFive m i = five (Word m) i :=
  by rw [popFive,pop_degree,five];split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

theorem passes_pivot {m : Table} (h : Pivot count n (Word m) x y) : sweepPivot count n m x y a b = true :=
  have first := h.endpoint
  have second := h.markers a b
  by
    simp only [sweepPivot,pop_degree,popFive_eq,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,
      Bool.and_eq_true_iff,Bool.or_eq_true_iff,Bool.not_eq_true',Nat.add_eq]
    exact ⟨(lt_or_ge count 3).elim (fun e => .inl (.inl e)) (fun e => (first e).imp_left Or.inr),
      Or.inr ((Bool.eq_false_or_eq_true (corners m x y a b)).elim
        (fun e => .inr (second (corners_ok e))) Or.inl)⟩

end T22.Split.Layers
