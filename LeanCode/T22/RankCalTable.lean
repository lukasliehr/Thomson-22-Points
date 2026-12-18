import T22.RankCalColumns

/-! Ratios on degree-19 chord intervals for all seven zonal multipliers. -/
noncomputable section
namespace T22.Price.Cal.Core
open T22.Price.Lanes (Box left right cut lo hi every every_spec idx Order p q)
open Finset CAP CAP.Enum
def p' (b : Box) (s : Segment) (j : J) (i : Order) : ℤ := val (p b i) (row s j)
def q' (b : Box) (s : Segment) (j : J) : ℤ := val (q b) (row s j)

def testRow (b : Box) (s : Segment) (j : J) : Bool :=
  let a := left b s
  let c := right b s
  let d := den a c j
  decide (0 < d) && decide (q' b s j * d ≤ 2^26 * num a c 0 j) &&
    every (fun i : Order =>
      let u := 2^26 * num a c (i.val+1) j
      decide (p' b s j i * d ≤ u) && decide (u ≤ (p' b s j i+1) * d))


def verify (b : Box) : Bool := every fun s => every (testRow b s)
structure Good (b : Box) : Prop where
  checked : verify b = true

variable {b : Box}
theorem rows (hb : Good b) (s : Segment) (j : J) : testRow b s j = true :=
  every_spec (every_spec hb.checked s) j

theorem den_pos (hb : Good b) (s : Segment) (j : J) :
    0 < den (left b s) (right b s) j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows hb s j)).1).1

theorem base_low (hb : Good b) (s : Segment) (j : J) :
    q' b s j * den (left b s) (right b s) j ≤ 2^26 * num (left b s) (right b s) 0 j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows hb s j)).1).2

theorem bounds (hb : Good b) (s : Segment) (j : J) (i : Order) :
    p' b s j i * den (left b s) (right b s) j ≤
      2^26 * num (left b s) (right b s) (i.val+1) j ∧
    2^26 * num (left b s) (right b s) (i.val+1) j ≤
      (p' b s j i+1) * den (left b s) (right b s) j :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp
    (every_spec (Bool.and_eq_true_iff.mp (rows hb s j)).2 i)
  ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

theorem common_pos : (0:ℝ) < common := by norm_num [common, grid, T22.Price.Basis.grid]

theorem combine {x y r : ℝ} (f : Column) (h : ev x y f = common*r) :
    (∑ j : J, (wt x y j / common) * (f j:ℝ)) = r :=
  calc
    _ = ev x y f / common := by simp only [ev, sum_div, div_mul_eq_mul_div]
    _ = _ := by rw [h, mul_div_cancel_left₀ _ common_pos.ne']

end T22.Price.Cal.Core
