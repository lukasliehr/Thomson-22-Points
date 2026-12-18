import T22.DirectEnvelope

noncomputable section
namespace T22.Rank.Direct
open CAP Labels Finset
open scoped RealInnerProductSpace

theorem exchange (e i j : ℕ) (t : ℝ) :
    fee e i j t = fee e j i t :=
  have h (r : ℕ) : power i j r t = power j i r t :=
    sum_congr rfl fun k _ => by rw [mul_comm (Aug.y (min i 3) k r)]
  by simp only [fee,h,add_comm (coreDot e i t) (coreDot e j t), add_comm (norm2 i) (norm2 j)]

theorem swap_order (e a b : ℕ) (t : ℝ) :
    fee e (min a b - 4) (max a b - 4) t = fee e (a-4) (b-4) t :=
  (le_total a b).elim
    (fun h => by rw [min_eq_left h,max_eq_right h])
    (fun h => by rw [min_eq_right h,max_eq_left h,exchange])

theorem clamp (d : ℕ) : min (d-4) 3 = min d 7 - 4 := by omega

theorem amount_pair (q : ℕ) (Y : Config) (i j : Label) :
    amount (kind q i j) ⟪Y i,Y j⟫ = Aug.price q Y i j := by
  simp only [amount, Aug.price, Scalar.origin, kind, swap_order]
  simp only [Aug.fee, Aug.corr, Aug.power,
    Aug.diag, Aug.cls, fee, coreDot, power, norm2, clamp, edge_swap q j i, real_inner_comm (Y j) (Y i)]

end T22.Rank.Direct
