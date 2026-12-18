import T22.PriceAzimuth

/-! One entering and one exiting corner at each edge. The argument of
LocalStrongWind and LocalStrongAngles applies to the wider interval
once the opposite orientations and sector test have been supplied. -/
noncomputable section
namespace T22.Price.Fan
open Real Finset FaceDraw Drawing Rank.Labels Strong Strong.Polar
open scoped RealInnerProductSpace Classical

variable {Y : Config} {q : ℕ}

theorem pair_of_angles (hs : Census.State Y q) (hf : Price.Fan Y q)
    (k i : Label) (w : ℝ) :
    (∑ j, if Strong.Polar.direct q Y k i j then w else 0) = (if edge q k i then w else 0) ∧
    (∑ j, if Strong.Polar.direct q Y k j i then w else 0) = (if edge q k i then w else 0) :=
  if h : edge q k i = true then
    let ⟨a,b,ne,hab⟩ := card_eq_two.mp (common_faces hs.toValidCounts k i h)
    have ha : face q k i a = true := (mem_filter.mp (hab.symm ▸
      (show a ∈ ({a,b}:Finset Label) by simp) : a ∈ univ.filter (fun j => face q k i j = true))).2
    have hb : face q k i b = true := (mem_filter.mp (hab.symm ▸
      (show b ∈ ({a,b}:Finset Label) by simp) : b ∈ univ.filter (fun j => face q k i j = true))).2
    have he (p : Label → Prop) :
        (∑ j, if face q k i j = true ∧ p j then w else 0) =
          (if p a then w else 0) + (if p b then w else 0) := by
      simp only [ite_and]
      rw [← sum_filter,hab,sum_pair ne]
    have ho := hf.opposite ha hb ne
    by
      simp only [Strong.Polar.direct,face_flip q k i,vol_swap (Y k) (Y i),h,if_true]
      rw [he (fun j => 0 < -vol (Y k) (Y j) (Y i)),he (fun j => 0 < vol (Y k) (Y j) (Y i))]
      rw [vol_swap (Y k) (Y i) (Y a),vol_swap (Y k) (Y i) (Y b)] at ho
      rcases mul_neg_iff.mp ho with hab|hba <;>
        simp <;>
        split_ifs <;> simp_all <;> linarith
  else by simp [Strong.Polar.direct,face,h]

theorem corner_twice (hf : Price.Fan Y q) (k i j : Label) :
    (if face q i j k then Strong.corner Y i j k else 0) =
      (if Strong.Polar.direct q Y k i j then Strong.corner Y i j k else 0) +
      (if Strong.Polar.direct q Y k j i then Strong.corner Y j i k else 0) :=
  have he : Strong.corner Y j i k = Strong.corner Y i j k := by
    simp only [Strong.corner,angle,real_inner_comm (Y i) (Y j),mul_comm]
  if h : face q k i j = true then
    have ho := hf.proper h
    (lt_or_gt_of_ne ho).elim
      (fun e => by simp [Strong.Polar.direct,face_flip q k i,← cyclic_face q k i j,h,
        vol_swap (Y k) (Y j) (Y i),e,he,e.not_gt])
      (fun e => by simp [Strong.Polar.direct,face_flip q k i,← cyclic_face q k i j,h,
        vol_swap (Y k) (Y j) (Y i),e,e.not_gt])
  else by simp [Strong.Polar.direct,face_flip q k i,← cyclic_face q k i j,h]

theorem contact_leave (hs : Census.State Y q) (hf : Price.Fan Y q)
    (k : Label) (f : Label → ℝ) :
    (∑ i, ∑ j, if Strong.Polar.direct q Y k i j then f i else 0) =
      ∑ i, if edge q k i then f i else 0 :=
  sum_congr rfl fun i _ => (pair_of_angles hs hf k i (f i)).1

theorem contact_enter (hs : Census.State Y q) (hf : Price.Fan Y q)
    (k : Label) (f : Label → ℝ) :
    (∑ i, ∑ j, if Strong.Polar.direct q Y k i j then f j else 0) =
      ∑ j, if edge q k j then f j else 0 :=
  sum_comm.trans (sum_congr rfl fun j _ => (pair_of_angles hs hf k j (f j)).2)

theorem fan_sum (hs : Census.State Y q) (hf : Price.Fan Y q)
    (k : Label) (c : Chart Y k) :
    (∑ i, ∑ j, if Strong.Polar.direct q Y k i j then Strong.corner Y i j k else 0) = 2*π :=
  have hk : (Rank.neighbors q k).Nonempty := card_pos.mp
    ((show 0 < 4 by decide).trans_le ((hs.deg k).1.trans_eq (Price.degree_card q k).symm))
  let ⟨m,hm,hφ⟩ := exists_min_image _ c.φ hk
  have em := (Price.neighbor _ _ _).mp hm
  have hl (u) (a : edge q k u = true) : c.φ m ≤ c.φ u :=
    hφ u ((Price.neighbor _ _ _).mpr a)
  let w := fun j => if j = m then 2*π else 0
  have he (i j) :
      (if Strong.Polar.direct q Y k i j then Strong.corner Y i j k else 0) =
      (if Strong.Polar.direct q Y k i j then c.φ j else 0) - (if Strong.Polar.direct q Y k i j then c.φ i else 0) +
      (if Strong.Polar.direct q Y k i j then w j else 0) :=
    if h : Strong.Polar.direct q Y k i j then
      by simpa only [w,if_pos h] using corner_arc hs hf c h.1 em hl h.2
    else by simp [h]
  have hm' : ∑ i, (if edge q k i then w i else 0) = 2*π :=
    calc
      _ = ∑ i, w i := sum_congr rfl (fun i _ =>
        if h : i = m then by simp [h,em] else by simp [w,h])
      _ = _ := by simp [w]
  by
    simp only [he,sum_add_distrib,sum_sub_distrib]
    rw [contact_enter hs hf k c.φ,contact_leave hs hf k c.φ,
      contact_enter hs hf k w,sub_self,zero_add,hm']

theorem angle_sum (hs : Census.State Y q) (hf : Price.Fan Y q) :
    Angles q Y :=
  fun k =>
    let ⟨c⟩ := chart hs.minimal.1 k
    have ht := fan_sum hs hf k c
    have ht' : (∑ i, ∑ j, if Strong.Polar.direct q Y k j i then Strong.corner Y j i k else 0) = 2*π :=
      sum_comm.trans ht
    by simp only [corner_twice hf k, sum_add_distrib, ht, ht']; ring

end T22.Price.Fan
