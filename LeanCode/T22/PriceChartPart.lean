import T22.PriceChartLink

/-! The assembled cost for a single edge in a face. Constants are
measured in units of 2⁻⁵⁶ and all twelve function weights in 2⁻³⁰. -/
noncomputable section
namespace T22.Price.Chart.Detail
open Rank.Labels Strong CAP Replay
open Rank (Label)
open Nonedge (Input)
open scoped Classical
set_option maxHeartbeats 1300000

def fixed (d : Detail) (q : ℕ) (i j k : Label) (a r : Bool) : ℤ :=
  let p := record d.input.base
  0 - p.minPair i j - 2^26 * ((if a then p.arc i j + p.arc j i else 0) +
    2 * (if r then p.loss i j else 0)) +
    code q i j k * (d.adjust i j + if a then 2^26 * d.share i j 0 else 0)

def directedPart (d : Detail) (q : ℕ) (i j k : Label) (a r : Bool) : Part :=
  ⟨d.fixed q i j k a r,d.weights q i j k,link d.input i j k,if a then d.β i j else 0⟩

def part (d : Detail) (q : ℕ) (i j k : Label) (a r : Bool) : Part :=
  if i < j then d.directedPart q i j k a r else (d.directedPart q j i k a r).reverse

variable {i j : Label}

theorem directed_value (d : Detail) (q : ℕ) (lt : i < j) (k : Label)
    (a r : Bool) (x y z : ℝ) :
    (d.directedPart q i j k a r).value x y z = 2^56 * side d.plan q i j k a r x y z := by
  have hs : d.plan.sheet = (record d.input.base).sheet := rfl
  have ht : d.plan.transfer = d.transfer := rfl
  have hb : d.plan.β i j = (d.β i j:ℝ)/2^30 := rfl
  rw [Part.value,directedPart,side,if_pos lt]
  simp only [axis,link_eq,fixed,hs,ht,hb,Record.sheet,transfer,
    Int.cast_ite,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_zero,
    Int.cast_ofNat,Int.cast_pow,code_sign]
  cases a <;> cases r <;> simp only [if_true,Bool.false_eq_true,if_false] <;> ring

theorem scaled (d : Detail) (q : ℕ) (lt : i < j) (k : Label)
    (a r : Bool) (x y z : ℝ) :
    2^56 * pay d.plan q i j k a r x y z =
      (d.directedPart q i j k a r).value x y z + 2^26 * d.α k * Strong.angle x y z := by
  have h : d.plan.α k = (d.α k:ℝ)/2^30 := rfl
  rw [d.directed_value q lt,pay,h,show side d.plan q j i k a r x z y = 0 from if_neg lt.asymm]
  ring

theorem calculate (d : Detail) (q : ℕ) (ne : i ≠ j) (k : Label)
    (a r : Bool) (x y z : ℝ) :
    2^56 * pay d.plan q i j k a r x y z =
      (d.part q i j k a r).value x y z + 2^26 * d.α k * Strong.angle x y z :=
  (lt_or_gt_of_ne ne).elim
    (fun lt => by rw [part,if_pos lt,d.scaled q lt])
    (fun gt => by rw [part,if_neg gt.asymm,Part.reverse_value,← pay_rev,d.scaled q gt,angle_rev x y z])

end T22.Price.Chart.Detail
