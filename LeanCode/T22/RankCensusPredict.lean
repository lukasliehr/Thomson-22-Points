import T22.RankCensusDelta
import T22.RankCensusPage

/-! Evaluate child histograms using constant-time updates to
the two parent counts at each proposed pair of markers. -/
noncomputable section
namespace T22.Split.LowRank.Fast
open Finset CAP CAP.Enum Rank.Labels Layers
variable {n q B s r : ℕ} {i : Vertex} {R : Ring}

def flag (k t : ℕ) := (Nat.beq t k).toNat

def update (f : ℕ → ℕ) (before d l h x y : ℕ) :=
  Nat.sub (Nat.add (Nat.add (Nat.add (Nat.add before (f l)) (f h))
    (f (Nat.succ x))) (f (Nat.succ y)))
      (Nat.add (Nat.add (Nat.add (f d) (f 0)) (f x)) (f y))

def moved (m : Table) (R : Ring) (s r : ℕ) (f : ℕ → ℕ) (before : ℕ) :=
  update f before R.d (Nat.sub (Nat.add (Nat.add R.d s) 2) r)
     (Nat.sub (Nat.add r 2) s) (population (m (R.order.fn (vertex s))))
       (population (m (R.order.fn (vertex r))))

theorem moved_eq (L : SliceArc q n i R s r) (hq : layout q = true) (f : ℕ → ℕ) :
    moved (parent q) R s r f (∑ j, f (hood (edge q) j).card) =
    ∑ j, f (hood (newEdge q n i R s r) j).card := by
  simp only [moved,update,Nat.add_eq,Nat.sub_eq,Nat.succ_eq_add_one,pop_degree,parent_eq hq]
  have eq := change L f
  omega

def boundary (B n u w : ℕ) :=
  frcN (Nat.add u (Nat.succ n)) fun t =>
    Nat.blt 25 t || (Nat.ble 24 t && Nat.blt (Nat.add 22 B) (Nat.add t w))

def estimate (B n count high q : ℕ) (R : Ring) (s r : ℕ) :=
  frcN (population (parent q (R.order.fn (vertex s)))) fun x =>
  frcN (population (parent q (R.order.fn (vertex r)))) fun y =>
  frcN (Nat.sub (Nat.add (Nat.add R.d s) 2) r) fun l =>
  frcN (Nat.sub (Nat.add r 2) s) fun h =>
  boundary B n (update (flag 4) count R.d l h x y) (update (flag 7) high R.d l h x y)

theorem four_eq (G : AdjTable) : fours G = ∑ j, flag 4 (hood G j).card := by
  rw [←flags]
  exact sum_congr rfl fun i _ => by
    unfold isFour flag
    symm
    split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

theorem seven_eq (G : AdjTable) : sevens G = ∑ j, flag 7 (hood G j).card := by
  have e : (∑ i, sevenFlag G i) = sevens G := by
    simp only [sevenFlag,sevens,sum_boole,Nat.cast_id]
  rw [←e]
  exact sum_congr rfl fun i _ => by
    unfold sevenFlag flag
    symm
    split <;> simp_all [Bool.eq_false_iff,Nat.beq_eq]

theorem predict (L : SliceArc q n i R s r) (hq : layout q = true) (hp : prefixOK R = true) :
    estimate B n (fourCount (parent q)) (seven (parent q)) q R s r =
    over B (Nat.succ n) (activeRows q n i R s r) := by
  have t : estimate B n (fourCount (parent q)) (seven (parent q)) q R s r =
      boundary B n (moved (parent q) R s r (flag 4) (fourCount (parent q)))
        (moved (parent q) R s r (flag 7) (seven (parent q))) := by
    simp only [estimate,Sym.forced,moved]
  rw [t,fourCount_sound,seven_sound,parent_eq hq,four_eq,seven_eq,moved_eq L hq,
    moved_eq L hq]
  rw [over,fourCount_sound,seven_sound,rows_ok hq L.hn L.hi L.hc hp L.hs L.hr,
    four_eq,seven_eq]
  rfl

end T22.Split.LowRank.Fast
#print axioms T22.Split.LowRank.Fast.predict
