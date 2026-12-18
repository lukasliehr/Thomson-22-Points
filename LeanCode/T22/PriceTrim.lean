import T22.PriceChartBook
import T22.LocalThree

/-! Actual contact degrees restrict the chart stream independently
of a numerical price. Once three fours are present, every degree-seven
or -eight vertex must have enough nonadjacent high-degree neighbors. -/
noncomputable section
namespace T22.Price.Trim
open Census Census.Three Rank.Labels Stages
open Chart.Book (Receipt)
open Finset CAP CAP.Enum

def Fits (q : ℕ) := fours q ≤ 3 ∧ (3 ≤ fours q → Profile q)

theorem valid {Y : Config} {q : ℕ} (s : State Y q) (b : Compatible Y q) (h : ThreeBound Y) :
    Fits q :=
  have f (u : 3 ≤ fours q) : fours q ≤ 3 :=
    have e : fours q = DrawingCounts.nDeg Y 4 := congrArg card (exact_fours s h u).1
    e.trans_le ((Nat.le_add_right _ _).trans h)
  ⟨if u : 3 ≤ fours q then f u else le_of_not_ge u,profile s b h⟩

def Live (q : ℕ) := ∃ Y : Config, State Y q ∧ Compatible Y q ∧ ¬ Full Y q ∧ ThreeBound Y

theorem Live.fits {q : ℕ} (h : Live q) : Fits q :=
  let ⟨_,s,b,_,e⟩ := h
  valid s b e

def Window (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → after_global.testBit i = true → after_charts.testBit i = false →
    Live (Census.weak.row i) → Receipt i

def From (a : ℕ) := Window a Census.weak.size

variable {a b c k : ℕ}

theorem base (h : Chart.Book.Window a b) : Window a b :=
  fun i l u src dst _ => h i l u src dst

theorem use (h : Receipt k) (e : Chart.Book.alone a b k = true) : Window a b :=
  base (Chart.Book.leaf h e)

theorem other (h : ¬ Live (Census.weak.row k)) (e : Chart.Book.alone a b k = true) :
    Window a b :=
  fun i l u ha hb p =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact (h (r ▸ p)).elim

theorem bypass (h : ¬ Fits (Census.weak.row k)) (e : Chart.Book.alone a b k = true) :
    Window a b := other (fun v => h v.fits) e

theorem join (x : Window a b) (y : Window b c) : Window a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

def fourCount (q : ℕ) :=
  Lanes.add fun i : Vertex => (Nat.beq (Speed.degree q i) 4).toNat

theorem count_eq {q : ℕ} (h : q < 2^234) : fourCount q = fours q := by
  simp only [fourCount,Lanes.add_spec,Speed.degree_eq h]
  unfold fours
  suffices hsum : (∑ i : Vertex, (Nat.beq (Rank.degree q i) 4).toNat) =
      ∑ i : Vertex, if Rank.degree q i = 4 then (1:ℕ) else 0 by
    simpa only [sum_boole,Nat.cast_id] using hsum
  apply sum_congr rfl
  intro i _
  by_cases e : Rank.degree q i = 4
  · simp [e]
  · simp [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp e),e]

theorem reject_four {q : ℕ} (h : q < 2^234) (e : 4 ≤ fourCount q) : ¬ Fits q :=
  fun p => (show ¬ 4 ≤ 3 by decide) ((e.trans_eq (count_eq h)).trans p.1)

theorem reject_seven {q : ℕ} (h : q < 2^234) (f : 3 ≤ fourCount q)
    (i : Vertex) (e : 7 ≤ Speed.degree q i)
    (t : ∀ j, edge q i j = true → Speed.degree q j < 6) : ¬ Fits q :=
  fun p =>
    let ⟨j,he,hj⟩ := (p.2 (f.trans_eq (count_eq h))).seven i (e.trans_eq (Speed.degree_eq h i))
    (t j he).not_ge (hj.trans_eq (Speed.degree_eq h j).symm)

theorem reject_eight {q : ℕ} (h : q < 2^234) (f : 3 ≤ fourCount q)
    (i : Vertex) (e : 8 ≤ Speed.degree q i)
    (t : ∀ j k, j ≠ k → edge q i j = true → edge q i k = true →
      6 ≤ Speed.degree q j → 6 ≤ Speed.degree q k → edge q j k = true) : ¬ Fits q :=
  fun p =>
    let ⟨j,k,u,v,w,a,b,c⟩ := (p.2 (f.trans_eq (count_eq h))).eight i (e.trans_eq (Speed.degree_eq h i))
    Bool.false_ne_true (c.symm.trans
      (t _ _ u v w (a.trans_eq (Speed.degree_eq h j).symm) (b.trans_eq (Speed.degree_eq h k).symm)))

end T22.Price.Trim
