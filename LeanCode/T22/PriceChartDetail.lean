import T22.PriceChartTensor
import T22.ParamOuterInput
import T22.PriceSpeed

/-! Price data in the units used by the triangle solver. A free constant
may be added to each oriented transfer. This moves the exact lower bound
from one face to the other without changing their sum. -/
noncomputable section
namespace T22.Price.Chart
open Finset Rank.Labels Strong CAP
open Rank (Label)
open Replay
open Nonedge (Input)
open scoped Classical
set_option maxHeartbeats 1100000

structure Detail where
  input : Input
  angle : ℕ
  beta : ℕ
  shares : Fin 5 → ℕ
  shift : ℕ

namespace Detail

def α (d : Detail) (i : Label) : ℤ := 2*((slot 34 d.angle i.val:ℤ) - 2^33)
def β (d : Detail) (i j : Label) : ℤ := 2*(slot 32 d.beta (ij i j):ℤ)
def share (d : Detail) (i j : Label) (k : Fin 5) : ℤ :=
  2*((slot 34 (d.shares k) (ij i j):ℤ) - 2^33)
def adjust (d : Detail) (i j : Label) : ℤ := (slot 64 d.shift (ij i j):ℤ) - 2^63

def curve (d : Detail) (i j : Label) (t : ℝ) :=
  (d.share i j 1:ℝ) * Edge.basis t 8 + d.share i j 2 * Edge.basis t 9 +
    d.share i j 3 * Edge.basis t 10 + d.share i j 4 * Edge.basis t 11

def transfer (d : Detail) (i j : Label) (t : ℝ) (w : Bool) :=
  (d.adjust i j:ℝ) / 2^56 +
    ((if w then (d.share i j 0:ℝ) else 0) + d.curve i j t) / 2^30

def plan (d : Detail) : Plan := d.input.plan
  (fun i => d.α i / 2^30) (fun i j => d.β i j / 2^30) d.transfer

theorem beta_pos (d : Detail) (i j : Label) : 0 ≤ d.plan.β i j := by
  change 0 ≤ (d.β i j:ℝ) / 2^30
  unfold β
  positivity

def code (q : ℕ) (i j k : Label) : ℤ := Rank.total fun l =>
  if face q i j l then if l < k then 1 else if k < l then -1 else 0 else 0

theorem code_sign (q : ℕ) (i j k : Label) :
    (code q i j k : ℝ) = sign q i j k := by
  simp only [code,Rank.total_eq,Int.cast_sum,Int.cast_ite,Int.cast_zero,Int.cast_one,Int.cast_neg,
    sign,orient]

def coord_vec (z : Fin 7 → ℤ) (w : ℤ) (s : Fin 5 → ℤ) : Tri.Vec :=
  ![2^30,z 0,z 1,z 2,z 3,z 4,z 5,z 6,w*s 1,w*s 2,w*s 3,w*s 4]

def weights (d : Detail) (q : ℕ) (i j k : Label) : Tri.Vec :=
  coord_vec (get (matrix d.input.base) i j) (code q i j k) (d.share i j)

theorem combine (z : Fin 7 → ℤ) (w : ℤ) (s : Fin 5 → ℤ) (t : ℝ) :
    Tri.sum (coord_vec z w s) (fun r => Edge.basis t r) =
     2^30 * ((minus t)⁻¹ - 2*(∑ r, (z r:ℝ)*Rank.leg (r.val+1) t)/2^30) + w *
       ((s 1:ℝ) * Edge.basis t 8 + s 2 * Edge.basis t 9 +
         s 3 * Edge.basis t 10 + s 4 * Edge.basis t 11) := by
  norm_num [Tri.sum,Fin.sum_univ_succ,Edge.basis,coord_vec]
  ring!

theorem axis (d : Detail) (q : ℕ) (i j k : Label) (t : ℝ) :
    Tri.sum (d.weights q i j k) (fun r => Edge.basis t r) =
      2^30 * chargeAt d.plan i j t + sign q i j k * d.curve i j t := by
  rw [weights,get_eq,combine,code_sign]
  rfl

end Detail
end T22.Price.Chart
