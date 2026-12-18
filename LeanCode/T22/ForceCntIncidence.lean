import T22.ForceCntModel

/-! Count each unordered labelled triple once, keeping its three contact
bits. The incidence identities distinguish wedges, triangles and marked sides. -/
noncomputable section
namespace T22.ForceCnt
open T22.DrawingCounts
open Rank hiding gram degree neighbors
open T22.Rank.TripleSum T22.ForceLocal Finset

def contact (Y : Config) (i j : I) : ℝ := bit (tag Y i j)
def shared (Y : Config) (i j : I) : ℝ := (neighbors Y i ∩ neighbors Y j).card

theorem contact_as (Y : Config) (i j : I) :
    contact Y i j = if j ∈ neighbors Y i then 1 else 0 :=
  if h : j ∈ neighbors Y i then by simp [contact,bit,tag,flag,h]
  else by simp [contact,bit,tag,flag,h]

theorem contact_swap (Y : Config) (i j : I) : contact Y i j = contact Y j i :=
  congrArg bit (tag_swap _ _ _)

theorem contact_zero (Y : Config) (i : I) : contact Y i i = 0 := by
  simp [contact,bit,tag,flag_diag]

theorem contact_pos (Y : Config) (i j : I) : 0 ≤ contact Y i j :=
  Nat.cast_nonneg _

theorem contact_sum (Y : Config) (i : I) : ∑ j, contact Y i j = (degree Y i : ℝ) := by
  simp [contact_as,degree]

theorem contact_col (Y : Config) (k : I) : ∑ i, contact Y i k = (degree Y k : ℝ) :=
  (sum_congr rfl (fun _ _ => contact_swap _ _ _)).trans (contact_sum Y k)

theorem shared_sum (Y : Config) (i j : I) :
    ∑ k, contact Y i k * contact Y j k = shared Y i j :=
  have e (k : I) : contact Y i k * contact Y j k =
      if k ∈ neighbors Y i ∩ neighbors Y j then (1:ℝ) else 0 := by
    simp only [contact_as,mem_inter,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,ite_and]
    split_ifs <;> simp_all
  by
    simp only [e,shared,sum_boole]
    exact congrArg (fun t : Finset I => (t.card : ℝ)) (by ext x; simp)

theorem shared_swap (Y : Config) (i j : I) : shared Y i j = shared Y j i := by
  rw [shared,shared,inter_comm]

theorem shared_self (Y : Config) (i : I) : shared Y i i = degree Y i := by
  simp [shared,degree]

theorem pairs_edges (Y : Config) (m : ℕ) (h : sumDeg Y = 2*m) : pairs (contact Y) = m :=
  have he : (∑ i, ∑ j, contact Y i j) = (∑ i, contact Y i i) + 2 * pairs (contact Y) :=
    Rank.split_sum _ (contact_swap Y)
  have hm : (∑ i, (degree Y i : ℝ)) = 2*(m : ℝ) := by
    exact_mod_cast h
  by
    simp only [contact_sum,contact_zero,sum_const_zero] at he
    linarith only [he,hm]

theorem shared_total (Y : Config) : (∑ i, ∑ j, shared Y i j) = ∑ i, (degree Y i : ℝ)^2 :=
  calc
    _ = ∑ i, ∑ k, contact Y i k * (degree Y k : ℝ) :=
      sum_congr rfl fun i _ =>
        have hh := sum_comm (s := univ) (t := univ)
          (f := fun j k : I => contact Y i k * contact Y j k)
        by simpa only [shared_sum,← mul_sum,contact_col] using hh
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,contact_col,sq]

theorem pairs_shared {Y : Config} (hd : Degrees Y) :
    pairs (shared Y) = (wedges Y : ℝ) :=
  have he : (∑ i, ∑ j, shared Y i j) = (∑ i, shared Y i i) + 2 * pairs (shared Y) :=
    Rank.split_sum _ (shared_swap Y)
  have h (i : I) : (degree Y i : ℝ)^2 = (degree Y i : ℝ) + 2 * ((degree Y i).choose 2 : ℕ) :=
    have hd' : degree Y i = 4 ∨ degree Y i = 5 ∨ degree Y i = 6 ∨ degree Y i = 7 := by
      have hl := hd.lower i
      have hu := hd.upper i
      omega
    hd'.elim (fun e => by norm_num [e,Nat.choose]) fun q =>
      q.elim (fun e => by norm_num [e,Nat.choose]) fun r =>
        r.elim (fun e => by norm_num [e,Nat.choose]) (fun e => by norm_num [e,Nat.choose])
  by
    rw [shared_total] at he
    simp only [h,shared_self,sum_add_distrib,← mul_sum] at he
    exact (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel he)).symm.trans
      (by simp only [wedges,Nat.cast_sum])

end T22.ForceCnt
