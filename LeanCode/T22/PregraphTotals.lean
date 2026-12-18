import T22.PregraphTax

/-! The four triple multiplicities are determined by the three elementary
symmetric functions of the contact bits. -/
noncomputable section
namespace T22.Pregraph
open Rank hiding gram degree neighbors
open T22.Rank.TripleSum T22.ForceLocal Finset

def lift3 (Y : Frame) (f : Side → Side → Side → ℝ) : Triple :=
  fun i j k => f (tag Y i j) (tag Y i k) (tag Y j k)

theorem triple_sub (s t : Triple) :
    triples (fun i j k => s i j k - t i j k) = triples s - triples t := by
  simp only [triples,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by split_ifs <;> simp

theorem triple_mul (c : ℝ) (s : Triple) :
    triples (fun i j k => c*s i j k) = c * triples s := by
  simp only [triples, mul_sum,mul_ite,mul_zero]

theorem triple_div (s : Triple) (c : ℝ) :
    triples (fun i j k => s i j k / c) = triples s / c := by
  simp only [triples, sum_div,ite_div,zero_div]

theorem pairs_scale (c : ℝ) (f : Products) :
    pairs (fun i j => c * f i j) = c * pairs f := by
  simp only [pairs,mul_sum,mul_ite,mul_zero]

theorem edge_total (Y : Frame) (m : ℕ) (hm : sumDeg Y = 2*m) :
    triples (lift3 Y edgeSum) = 20*(m : ℝ) :=
  let s := fun i j (_ : I) => contact Y i j
  have h (i j : I) (h : i < j) : shareSum s i j = 20*contact Y i j := by
    simp only [third_sum,s,sum_const,third_count h.ne,nsmul_eq_mul,Nat.cast_ofNat]
  have eq : pairs (shareSum s) = pairs (fun i j => 20*contact Y i j) :=
    le_antisymm (pairs_mono fun i j hi => (h i j hi).le) (pairs_mono fun i j hi => (h i j hi).ge)
  (share_identity s).symm.trans
    (eq.trans ((pairs_scale 20 (contact Y)).trans (congrArg (20*·) (pairs_edges Y m hm))))

theorem wedge_total {Y : Frame} (hd : Degrees Y) :
    triples (lift3 Y wedgeSum) = (wedges Y : ℝ) :=
  let s := fun i j k => contact Y i k * contact Y j k
  have hs : shareSum s = shared Y :=
    funext fun i => funext fun j => (third_sum s i j).trans (third_product Y i j)
  have ht : lift3 Y wedgeSum = shares s :=
    funext fun i => funext fun j => funext fun k => by
      simp only [lift3,wedgeSum,shares,s,
        show ∀ u v, bit (tag Y u v) = contact Y u v from fun _ _ => rfl,
        contact_swap Y k j,contact_swap Y k i,contact_swap Y j i]
      ring
  (congrArg triples ht).trans ((share_identity s).symm.trans
    ((congrArg pairs hs).trans (pairs_shared hd)))

theorem triangle_total (Y : Frame) : triples (lift3 Y triSum) = 40 :=
  let s := fun i j k => contact Y i j * (contact Y i k * contact Y j k)
  have hs : shareSum s = fun i j => 2 * contact Y i j :=
    funext fun i => funext fun j =>
      (third_sum s i j).trans <| (mul_sum (thirds i j) (fun k => contact Y i k * contact Y j k) (contact Y i j)).symm.trans <|
        (congrArg (contact Y i j * ·) (third_product Y i j)).trans <|
          if he : j ∈ neighbors Y i then by rw [shared_at_edge he,mul_comm]
          else by simp [contact_as,he]
  have ht : shares s = fun i j k => 3 * lift3 Y triSum i j k :=
    funext fun i => funext fun j => funext fun k => by
      simp only [lift3,triSum,shares,s,
        show ∀ u v, bit (tag Y u v) = contact Y u v from fun _ _ => rfl,
        contact_swap Y k j,contact_swap Y k i,contact_swap Y j i]
      ring
  have e := share_identity s
  by rw [hs,ht,pairs_scale,pairs_edges Y 60 Y.twice,triple_mul,Nat.cast_ofNat] at e; linarith only [e]

structure Multiplicity (Y : Frame) (m T W : ℝ) : Prop where
  e : triples (lift3 Y edgeSum) = 20*m
  w : triples (lift3 Y wedgeSum) = W
  t : triples (lift3 Y triSum) = T

namespace Data
variable (D : Data) {Y : Frame} {m T W : ℝ}

def fee (x y w : Side) := D.loss (nEdge x y w)

theorem fee_id (x y w : Side) :
    D.fee x y w = (D.l₀ * (1 - edgeSum x y w + wedgeSum x y w - triSum x y w) +
      D.l₁ * (edgeSum x y w - 2*wedgeSum x y w + 3*triSum x y w) +
      D.l₂ * (wedgeSum x y w - 3*triSum x y w) + D.l₃ * triSum x y w) / (2^49*10^9) := by
  cases hx : x.e <;> cases hy : y.e <;> cases hw : w.e <;>
    norm_num [fee,loss,nEdge,edgeSum,wedgeSum,triSum,bit,hx,hy,hw]

theorem affine_total (h : Multiplicity Y m T W) :
    triples (lift3 Y D.affine) = (D.a*m + D.b*T + D.g*W + D.d)/2^49 := by
  change triples (fun i j k => (D.a * lift3 Y edgeSum i j k / 20 + D.b * lift3 Y triSum i j k +
    D.g * lift3 Y wedgeSum i j k + D.d/1540) / 2^49) = _
  simp only [triple_div,triples_add,triple_mul,triples_constant,h.e,h.w,h.t]
  ring

theorem fee_total (h : Multiplicity Y m T W) :
    triples (lift3 Y D.fee) = ((1540 - 20*m + W - T)*D.l₀ + (20*m - 2*W + 3*T)*D.l₁ +
      (W - 3*T)*D.l₂ + T*D.l₃) / (2^49*10^9) := by
  have eq : lift3 Y D.fee = fun i j k =>
      (D.l₀ * (1 - lift3 Y edgeSum i j k + lift3 Y wedgeSum i j k - lift3 Y triSum i j k) +
      D.l₁ * (lift3 Y edgeSum i j k - 2 * lift3 Y wedgeSum i j k + 3 * lift3 Y triSum i j k) +
      D.l₂ * (lift3 Y wedgeSum i j k - 3 * lift3 Y triSum i j k) +
      D.l₃ * lift3 Y triSum i j k) / (2^49*10^9) :=
    funext fun i => funext fun j => funext fun k => D.fee_id _ _ _
  simp only [eq,triple_div,triples_add,triple_sub,triple_mul,triples_constant,h.e,h.w,h.t]
  ring

end Data

end T22.Pregraph
