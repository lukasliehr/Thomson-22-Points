import T22.PregraphIncidence

/-! The degree and common-neighbour multipliers are signed on a triple.
They become nonnegative only after the 20 admissible third labels are summed. -/
noncomputable section
namespace T22.Pregraph
open Rank hiding gram degree neighbors
open T22.Rank.TripleSum T22.ForceLocal Finset

def thirds (i j : I) := univ.filter (fun k : I => i ≠ k ∧ j ≠ k)

variable {i j : I}

theorem third_sum (s : Triple) (i j : I) :
    shareSum s i j = ∑ k ∈ thirds i j, s i j k := (sum_filter _ _).symm

theorem third_count (h : i ≠ j) : (thirds i j).card = 20 :=
  have he : thirds i j = (univ.erase i).erase j := by
    ext k
    simp [thirds,ne_comm,and_comm]
  by simp [he,Ne.symm h,I]

theorem third_linear (Y : Frame) (h : i ≠ j) :
    ∑ k ∈ thirds i j, (contact Y i k+contact Y j k) =
      degree Y i + (degree Y j : ℝ) - 2*contact Y i j :=
  have he (k : I) :
      (if i ≠ k ∧ j ≠ k then contact Y i k+contact Y j k else 0) =
        contact Y i k + contact Y j k - (if i = k then contact Y i j else 0) -
        (if j = k then contact Y i j else 0) :=
    if hi : i = k then by simp [← hi,Ne.symm h,contact_zero,contact_swap Y j i]
    else if hj : j = k then by simp [← hj,h,contact_zero] else by simp [hi,hj]
  by
    simp only [thirds,sum_filter,he]
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true,contact_sum]
    ring

theorem third_product (Y : Frame) (i j : I) :
    ∑ k ∈ thirds i j, contact Y i k * contact Y j k = shared Y i j :=
  have he (k : I) :
      (if i ≠ k ∧ j ≠ k then contact Y i k * contact Y j k else 0) =
        contact Y i k * contact Y j k :=
    if hi : i = k then by simp [←hi,contact_zero]
    else if hj : j = k then by simp [←hj,contact_zero] else by simp [hi,hj]
  by simp only [thirds,sum_filter,he,shared_sum]

theorem shared_at_edge {Y : Frame} (he : j ∈ neighbors Y i) : shared Y i j = 2 :=
  have h := (Price.neighbor Y.q i j).mp he
  have eq := (lt_or_gt_of_ne (Price.different h)).elim
      (fun lt => Y.state.adj i j lt h) (fun gt =>
        (Rank.common_swap _ _ _).trans (Y.state.adj j i gt ((Rank.edge_swap _ _ _).trans h)))
  by unfold shared; exact_mod_cast ((Rank.common_card _ _ _).trans eq : (neighbors Y i ∩ neighbors Y j).card = 2)

namespace Data
variable (D : Data) (Y : Frame)

def charge (i j k : I) := D.tax (tag Y i j) (tag Y i k) (tag Y j k)

theorem charge_sum (h : i ≠ j) :
    shareSum (D.charge Y) i j =
      ((degree Y i : ℝ) + degree Y j - 8) * D.lo (tag Y i j) +
      (2*(D.maxval:ℝ) - (degree Y i : ℝ) - degree Y j) * D.hi (tag Y i j) +
      (2-shared Y i j)*contact Y i j*(D.common (tag Y i j) + series D.transfer (tag Y i j).normArg) := by
  rw [third_sum]
  simp only [charge,tax,show ∀ u v, bit (tag Y u v) = contact Y u v from fun _ _ => rfl,
    sum_add_distrib,sum_sub_distrib, ← sum_mul, ← mul_sum,sum_const,nsmul_eq_mul,third_count h,
    Nat.cast_ofNat,third_product]
  exact
    have eq := (sum_add_distrib (s := thirds i j) (f := contact Y i) (g := contact Y j)).symm.trans
      (third_linear Y h)
    by linarith only [congrArg (fun u => u * D.lo (tag Y i j)) eq,
      congrArg (fun u => u * D.hi (tag Y i j)) eq]

theorem charge_nonneg (hd : Degrees Y) (hmax : ∀ i, degree Y i ≤ D.maxval) (h : i ≠ j) :
    0 ≤ shareSum (D.charge Y) i j :=
  have hl : 8 ≤ (degree Y i : ℝ) + degree Y j :=
    by exact_mod_cast (show 8 ≤ degree Y i + degree Y j from Nat.add_le_add (hd.lower i) (hd.lower j))
  have hu : (degree Y i : ℝ) + degree Y j ≤ 2 * (D.maxval:ℝ) :=
    by exact_mod_cast (show degree Y i + degree Y j ≤ 2 * D.maxval from (Nat.add_le_add (hmax i) (hmax j)).trans_eq (two_mul _).symm)
  have hcommon : (2-shared Y i j) * contact Y i j = 0 :=
    if he : j ∈ neighbors Y i then
      have hs : shared Y i j = 2 := shared_at_edge he
      by simp [hs]
    else by simp [contact_as,he]
  (add_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sos_nonneg D.lowF _))
    (mul_nonneg (show 0 ≤ 2*(D.maxval:ℝ) - (degree Y i : ℝ) - degree Y j by linarith only [hu])
      (sos_nonneg D.highF _))).trans_eq (by simpa only [hcommon,zero_mul,add_zero,lo,hi] using (D.charge_sum Y h).symm)

theorem tax_nonneg (hd : Degrees Y) (hmax : ∀ i, degree Y i ≤ D.maxval) :
    0 ≤ triples (shares (D.charge Y)) :=
  have h : pairs (fun _ _ => (0:ℝ)) ≤ pairs (shareSum (D.charge Y)) :=
    Rank.pairs_mono fun _ _ e => D.charge_nonneg Y hd hmax e.ne
  by simpa only [show pairs (fun _ _ => (0:ℝ)) = 0 by simp [pairs],share_identity] using h

end Data
end T22.Pregraph
