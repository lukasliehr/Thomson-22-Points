import T22.RankCensusSparse
import T22.SplitStrict

/-! The two fives alternative has an opposite split of a six-cycle.
In that case every old four is a marker. Thus all other non-star
splits are discarded without constructing any row of the child. -/
noncomputable section
namespace T22.Split.LowRank.Shift
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (Agrees extend)
open Fast (flag four_eq)
variable {n q s r count high : ℕ} {i : Vertex} {R : Ring} {b : Flat}
variable {p : Equiv.Perm Vertex}

def possible (q count : ℕ) (R : Ring) (s r : ℕ) :=
    Nat.beq (Nat.add s 2) r || Nat.beq (Nat.add R.d s) (Nat.add r 2) ||
    (Nat.beq R.d 6 &&
      Nat.ble count (Nat.add (frontFour (parent q) (R.order.fn (vertex s)))
        (frontFour (parent q) (R.order.fn (vertex r)))))

theorem possible_ok (L : SliceArc q n i R s r) (hq : layout q = true)
    (shape : Strict.Shape (newEdge q n i R s r) i (vertex n)) :
    possible q (fourCount (parent q)) R s r = true := by
  simp only [possible,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.add_eq,
    fourCount_sound,frontFour_eq,parent_eq hq]
  have near := L.near_card
  have far := L.far_card
  rcases shape with left|⟨x,y,none⟩
  · exact Or.inl (by omega)
  have d : R.d = 6 := by omega
  have eq := change L (flag 4)
  rw [←four_eq,←four_eq,Sparse.flag_four,Sparse.flag_four,none,d,
    show flag 4 0 = 0 from rfl,show flag 4 6 = 0 from rfl] at eq
  exact Or.inr ⟨d,by omega⟩

def admit (count high : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  if Nat.beq (tag R s r) 67108860 then !possible q count R s r
  else Fast.admit 3 count high b q n i R s r

theorem same (h : Agrees R p) (hs : s < R.d) (hr : r < R.d) :
    admit count high b q n i (extend R p) s r = admit count high b q n i R s r := by
  simp only [admit,possible,Short.tag_ext,Short.degree_eq,
    Short.head_eq h hs,Short.head_eq h hr,Fast.same h hs hr]

theorem skip (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (cap : Layers.Budget (newEdge q n i R s r) (n+1))
    (pv : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n))
    (shape : Strict.Shape (newEdge q n i R s r) i (vertex n))
    (free : Vacant q n)
    (ok : admit (fourCount (parent q)) (seven (parent q)) b q n i R s r = true) :
    ∃ t, Same (newEdge q n i R s r) (edge t) ∧ Target 3 (n+1) b t := by
  unfold admit at ok
  split at ok
  · rw [possible_ok ⟨free,hn,hi,hc,hs,hr⟩ hq shape] at ok
    contradiction
  · exact Fast.skip hq hn hi hc hp hs hr best cap pv free ok

end T22.Split.LowRank.Shift
#print axioms T22.Split.LowRank.Shift.possible_ok
#print axioms T22.Split.LowRank.Shift.skip
