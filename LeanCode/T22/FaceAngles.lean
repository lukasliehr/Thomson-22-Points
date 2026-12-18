import T22.FaceReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The angle estimates for degree six use two linear lower bounds for
the tangent radii. The bilinear tests reduce to products of endpoint gaps. -/
noncomputable section
open Real Finset T22.DrawingCounts
open scoped RealInnerProductSpace Classical
namespace T22.Drawing.Angle

def β := arccos (19 / 59)
def rad (t : ℝ) := √(1-t^2)
def Range (t : ℝ) := t ∈ Set.Icc (0.475 : ℝ) 0.795

theorem β_nonneg : 0 ≤ β := arccos_nonneg _
theorem β_lt : β < π/2 := arccos_lt_pi_div_two.mpr (by norm_num)
theorem cos_β : cos β = 19/59 := cos_arccos (by norm_num) (by norm_num)
theorem β_lower : π/3 ≤ β :=
  le_of_not_gt fun h =>
    have hi := cos_lt_cos_of_nonneg_of_le_pi β_nonneg
      (show π/3 ≤ π by linarith [pi_pos]) h
    by linarith only [hi,cos_β,cos_pi_div_three]

theorem Range.pos {u : ℝ} (h : Range u) : 0 < rad u :=
  sqrt_pos.mpr (by nlinarith [h.1,h.2])

theorem Range.line {u : ℝ} (h : Range u) : 1.281 - 0.85*u ≤ rad u :=
  le_sqrt_of_sq_le (by linarith only [h.1,h.2,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)])

theorem Range.tight {u : ℝ} (h : Range u) : √(59/21) * (1-u) ≤ rad u :=
  le_sqrt_of_sq_le (by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.mpr h.1) (show 0 ≤ 1-u by linarith [h.2])])

theorem near_gap {u v} (h : Range u) (k : Range v) :
    0.795-u*v < (1-2*(19/59)^2)*(rad u*rad v) :=
  have hs := mul_le_mul h.line k.line (by linarith [k.2]) h.pos.le
  by linarith only [hs, mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr k.1),
    mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr k.2),
    mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr k.2),
    mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr k.1)]

theorem far_gap {u v} (h : Range u) (k : Range v) :
    0.475-u*v ≤ (19/59)*(rad u*rad v) :=
  have hs := mul_le_mul h.tight k.tight
    (mul_nonneg (sqrt_nonneg _) (by linarith [k.2])) h.pos.le
  by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num)] at hs
    linarith only [hs,mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr k.1)]


theorem gap_small {u v z θ : ℝ} (h : Range u) (k : Range v) (hz : z ≤ 0.795)
    (e : cos θ * (rad u*rad v) = z-u*v) (nn : 0 ≤ θ) : π-2*β < θ :=
  have ht : cos (π-2*β) = 1-2*(19/59)^2 := by rw [cos_pi_sub,cos_two_mul,cos_β]; ring
  have hf : cos θ < cos (π-2*β) :=
    lt_of_mul_lt_mul_right (by rw [e,ht]; linarith only [hz,near_gap h k]) (mul_pos h.pos k.pos).le
  lt_of_not_ge fun hle => hf.not_ge (cos_le_cos_of_nonneg_of_le_pi nn
    (by linarith only [β_nonneg]) hle)

theorem gap_large {u v z θ : ℝ} (h : Range u) (k : Range v) (hz : z < 0.475)
    (e : cos θ * (rad u*rad v) = z-u*v) (nn : 0 ≤ θ) : β < θ :=
  have hf : cos θ < cos β :=
    lt_of_mul_lt_mul_right (by rw [e,cos_β]; linarith only [hz,far_gap h k]) (mul_pos h.pos k.pos).le
  lt_of_not_ge fun hle => hf.not_ge (cos_le_cos_of_nonneg_of_le_pi nn
    (by linarith only [β_lt,pi_pos]) hle)

variable {E F : Type} {Y : Config} {M : Map E F} {h : Contacts Y M} {i : Label}

structure Winding (h : Contacts Y M) (i : Label) where
  θ : Label → ℝ
  nn (j : Label) : 0 ≤ θ j
  total : ∑ j ∈ h.atlas.nbr i, θ j ≤ 2*π
  law (k j : Label) : Corner M k i j →
    cos (θ j) * (rad ⟪Y i,Y k⟫ * rad ⟪Y i,Y j⟫) = ⟪Y k,Y j⟫-⟪Y i,Y k⟫ * ⟪Y i,Y j⟫

theorem predecessor (h : Contacts Y M) {j} (e : Adj Y i j) : ∃ k, Corner M k i j :=
  have ⟨d,hs,ht⟩ := (h.edges i j).mp e
  ⟨M.src (M.step.symm d), M.step.symm d,rfl,
    (congrArg M.src (M.step.apply_symm_apply d)).trans hs,
    (congrArg (fun x => M.src (M.step x)) (M.step.apply_symm_apply d)).trans
      ((M.step_src d).trans ht)⟩

theorem sides {j} (g : Gaps Y) (e : Adj Y i j) : Range ⟪Y i,Y j⟫ :=
  have ne := mem_neighbors.mp e
  ⟨ne.2,(g.cap _ _ ne.1.symm).le⟩

theorem estimate [Fintype E] (w : Winding h i) (g : Gaps Y) (hd : Degrees Y) (fac : Facial Y M)
    (j : Label) (hj : j ∈ h.atlas.nbr i) :
    β - (if j ∈ h.atlas.sectors i then 3*β-π else 0) < w.θ j :=
  have e : Adj Y i j := Atlas.mem_nbr.mp hj
  have ⟨k,c⟩ := predecessor h e
  have ik := h.reverse (c.adj h).1
  have ne : k ≠ j := fun eq => c.not_rev h hd (eq ▸ c)
  if hj' : j ∈ h.atlas.sectors i then
    have hsm := gap_small (sides g ik) (sides g e) (g.cap _ _ ne).le (w.law k j c) (w.nn _)
    by rw [if_pos hj']; linarith only [hsm]
  else
    have far : ⟪Y k,Y j⟫ < 0.475 := lt_of_not_ge fun le =>
      have adj : Adj Y k j := mem_neighbors.mpr ⟨ne.symm,le⟩
      have tri := (fac k i j (c.adj h).1 e (h.reverse adj)).resolve_right
        (fun t => c.not_rev h hd t.corner)
      hj' (mem_filter.mpr ⟨hj, _, h.tri tri.turn⟩)
    by simpa only [if_neg hj',sub_zero] using gap_large (sides g ik) (sides g e) far (w.law k j c) (w.nn _)

theorem six [Fintype E] (w : Winding h i) (g : Gaps Y) (hd : Degrees Y) (fac : Facial Y M)
    (d : h.atlas.degree i = 6) : 3 ≤ (h.atlas.sectors i).card :=
  have hn : (h.atlas.nbr i).Nonempty := card_pos.mp ((by decide : 0 < 6).trans_eq d.symm)
  have hg := (sum_lt_sum_of_nonempty hn (estimate w g hd fac)).trans_le w.total
  have sub : h.atlas.sectors i ⊆ h.atlas.nbr i := filter_subset _ _
  have eq : (∑ j ∈ h.atlas.nbr i, if j ∈ h.atlas.sectors i then 3*β-π else 0) =
      (h.atlas.sectors i).card * (3*β-π) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
  have hgt : (6:ℝ)*β - (h.atlas.sectors i).card*(3*β-π) < 2*π :=
    by simpa only [sum_sub_distrib,eq,sum_const,nsmul_eq_mul,
      show (h.atlas.nbr i).card = 6 from d,Nat.cast_ofNat] using hg
  le_of_not_gt fun hlt =>
    have hh : ((h.atlas.sectors i).card:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt
    have hp := mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*β-π by linarith [β_lower])
    by linarith only [hgt,hp]

end T22.Drawing.Angle

