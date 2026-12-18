import T22.FaceWeighted
noncomputable section
open Real T22.Drawing.Angle
namespace T22.Drawing.Filter

theorem concave {l h x : ℝ} (hl : 0 ≤ l) (hh : h ≤ 1)
    (a : l ≤ x) (b : x ≤ h) :
    (h-x)*rad l + (x-l)*rad h ≤ (h-l)*rad x :=
  have s {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1) : rad u ^2 = 1-u^2 :=
    sq_sqrt (by nlinarith)
  have s₁ := s hl ((a.trans b).trans hh)
  have s₂ := s (hl.trans (a.trans b)) hh
  have s₃ := s (hl.trans a) (b.trans hh)
  have nn := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)
  have hr : 0 ≤ (h-l)*rad x := mul_nonneg (sub_nonneg.mpr (a.trans b)) (sqrt_nonneg _)
  have he : 0 ≤ (rad l-rad h)^2+(l-h)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  le_of_sq_le_sq
    (by linarith only [mul_nonneg nn he,congrArg ((h-x)*(h-l)*·) s₁,congrArg ((x-l)*(h-l)*·) s₂,congrArg ((h-l)^2*·) s₃]) hr

def fits (z c u v : ℝ) := z-u*v ≤ c*(rad u*rad v)

theorem fits.symm {z c u v : ℝ} (h : fits z c u v) : fits z c v u :=
  by simpa only [fits,mul_comm v u,mul_comm (rad v) (rad u)] using h

theorem fits.segment {z c l h x y : ℝ} (hc : 0 ≤ c) (lo : 0 ≤ l) (hi : h ≤ 1)
    (a : l ≤ x) (b : x ≤ h) (f : fits z c l y) (g : fits z c h y) : fits z c x y :=
  if e : l=h then (le_antisymm a (b.trans e.ge)) ▸ f
  else
    have n := mul_nonneg hc (show 0 ≤ rad y from sqrt_nonneg _)
    have lb := mul_le_mul_of_nonneg_left (show z-l*y ≤ c*(rad l*rad y) from f) (sub_nonneg.mpr b)
    have ub := mul_le_mul_of_nonneg_left (show z-h*y ≤ c*(rad h*rad y) from g) (sub_nonneg.mpr a)
    have u := mul_le_mul_of_nonneg_left (concave lo hi a b) n
    le_of_mul_le_mul_left (by linarith only [lb,ub,u]) (sub_pos.mpr ((a.trans b).lt_of_ne e))

theorem rectangle {z c l h x m n y : ℝ} (hc : 0 ≤ c)
    (lo : 0 ≤ l) (hi : h ≤ 1) (mo : 0 ≤ m) (ni : n ≤ 1)
    (a : x ∈ Set.Icc l h) (b : y ∈ Set.Icc m n)
    (f : fits z c l m) (g : fits z c h m) (r : fits z c l n) (s : fits z c h n) :
    fits z c x y :=
  (fits.segment hc mo ni b.1 b.2
   (fits.segment hc lo hi a.1 a.2 f g).symm (fits.segment hc lo hi a.1 a.2 r s).symm).symm

theorem endpoint (z c u v : ℝ) (hc : 0 ≤ c)
    (h : z-u*v ≤ 0 ∨ (0 ≤ 1-u^2 ∧ 0 ≤ 1-v^2 ∧ (z-u*v)^2 ≤ c^2*((1-u^2)*(1-v^2)))) :
    fits z c u v :=
  have nn := mul_nonneg hc (mul_nonneg (show 0 ≤ rad u from sqrt_nonneg _)
    (show 0 ≤ rad v from sqrt_nonneg _))
  h.elim (fun lt => lt.trans nn)
    fun h => le_of_sq_le_sq (by rw [mul_pow,mul_pow,rad,rad,sq_sqrt h.1,sq_sqrt h.2.1];exact h.2.2) nn

end T22.Drawing.Filter
