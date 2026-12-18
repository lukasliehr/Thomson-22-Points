import T22.LocalStrongWind

/-! Exact sum of all incident angles, including the two possible
orientations of each triangle. -/
namespace T22.Strong.Polar
open Real Finset FaceDraw Drawing Rank.Labels
open scoped RealInnerProductSpace Classical
noncomputable section

variable {Y : Config} {q : ℕ}

theorem total_leave (hs : Census.State Y q) (hf : Census.Full Y q) (nc : NoCross Y 0.470)
    (k : Label) (f : Label → ℝ) :
    (∑ i, ∑ j, if direct q Y k i j then f i else 0) =
      ∑ i, if edge q k i then f i else 0 :=
  sum_congr rfl fun i _ => (both hs hf nc k i (f i)).1

theorem total_enter (hs : Census.State Y q) (hf : Census.Full Y q) (nc : NoCross Y 0.470)
    (k : Label) (f : Label → ℝ) :
    (∑ i, ∑ j, if direct q Y k i j then f j else 0) =
      ∑ j, if edge q k j then f j else 0 :=
  sum_comm.trans (sum_congr rfl fun j _ => (both hs hf nc k j (f j)).2)

theorem directed_sum (hs : Census.State Y q) (hf : Census.Full Y q) (hn : Numerical Y)
    (s : Seed Y) (k : Label) (c : Chart Y k) :
    (∑ i, ∑ j, if direct q Y k i j then Strong.corner Y i j k else 0) = 2*π :=
  have hk : (Rank.neighbors q k).Nonempty := card_pos.mp
    ((show 0 < 4 by decide).trans_le ((hs.deg k).1.trans_eq (Price.degree_card q k).symm))
  let ⟨m,hm,hφ⟩ := exists_min_image _ c.φ hk
  have em := (Price.neighbor _ _ _).mp hm
  have hl (u) (a : Adj Y k u) : c.φ m ≤ c.φ u :=
    hφ u ((Price.neighbor _ _ _).mpr (hs.includes _ _ (adj_ne a) (adj_bound a)))
  let w := fun j => if j = m then 2*π else 0
  have he (i j) :
      (if direct q Y k i j then Strong.corner Y i j k else 0) =
      (if direct q Y k i j then c.φ j else 0) - (if direct q Y k i j then c.φ i else 0) +
      (if direct q Y k i j then w j else 0) :=
    if h : direct q Y k i j then
      have h₁ := Bool.and_eq_true_iff.mp h.1
      have h₂ := Bool.and_eq_true_iff.mp h₁.1
      by
        simp only [if_pos h]
        exact arc s c hn.gaps (contact hf h₂.1) (contact hf h₂.2) (contact hf h₁.2)
          (contact hf em) hl h.2
    else by simp [h]
  have hm' : ∑ i, (if edge q k i then w i else 0) = 2*π :=
    calc
      _ = ∑ i, w i := sum_congr rfl (fun i _ =>
        if h : i = m then by simp [h,em] else by simp [w,h])
      _ = _ := by simp [w]
  by
    simp only [he,sum_add_distrib,sum_sub_distrib]
    rw [total_enter hs hf hn.crossing k c.φ,total_leave hs hf hn.crossing k c.φ,
      total_enter hs hf hn.crossing k w,sub_self,zero_add,hm']

theorem angle_sum (hs : Census.State Y q) (hf : Census.Full Y q) (hn : Numerical Y) :
    Angles q Y :=
  let ⟨s⟩ := perturbed hs.minimal.1 hn.gaps hn.noncrossing
  fun k =>
    let ⟨c⟩ := chart hs.minimal.1 k
    have ht := directed_sum hs hf hn s k c
    have ht' : (∑ i, ∑ j, if direct q Y k j i then Strong.corner Y j i k else 0) = 2*π :=
      sum_comm.trans ht
    by simp only [double_arc hs hf hn.gaps k, sum_add_distrib, ht, ht']; ring

end
end T22.Strong.Polar
