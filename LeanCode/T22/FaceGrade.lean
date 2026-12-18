import T22.FaceIsolation

/-! Maximal completed valence nine. For the possible degree-ten case
the five nonadjacent neighbors would have angular gaps above 2π/5. -/
noncomputable section
open scoped RealInnerProductSpace Classical
open Finset T22.DrawingCounts Real
namespace T22.Drawing
variable {Y : Config} {T : Atlas} {q : ℕ} {i j k : Label}

namespace Five
open T22.Drawing.Angle (coordinates rad prodAt)
def step (i : Fin 5) : Fin 5 := i+1

theorem step_ne : ∀ i : Fin 5, step i ≠ i := by decide
theorem no_pair : ∀ i j : Fin 5, i = step j → step i = j → False := by decide

def nextDist (φ : Fin 5 → ℝ) (k : Fin 5) :=
  φ (step k) - φ k + if k = 4 then 2*π else 0

theorem next_cos (φ : Fin 5 → ℝ) (k : Fin 5) :
    cos (nextDist φ k) = cos (φ (step k) - φ k) :=
  if e : k = 4 then by rw [nextDist,if_pos e,Real.cos_add_two_pi] else by rw [nextDist,if_neg e,add_zero]

theorem total (φ : Fin 5 → ℝ) : ∑ i, nextDist φ i = 2*π := by
  simp [nextDist,step,sum_add_distrib,sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:Fin 5)) φ)

theorem next_pos (φ : Fin 5 → ℝ) (h : Monotone φ) (w : ∀ i j, φ i < φ j + 2*π)
    (k : Fin 5) : 0 ≤ nextDist φ k :=
  if e : k = 4 then
    by rw [nextDist,if_pos e]; linarith only [w k (step k)]
  else
    have he : k ≤ step k := (by decide : ∀ j : Fin 5, j ≠ 4 → j ≤ step j) k e
    by rw [nextDist,if_neg e,add_zero]; exact sub_nonneg.mpr (h he)


theorem gap {u v z t : ℝ} (hu : 0.626 < u) (hv : 0.626 < v)
    (u' : u < 0.795) (v' : v < 0.795) (hz : z < 0.475)
    (eq : cos t * (rad u * rad v) = z-u*v) (nn : 0 ≤ t) : 2*π/5 < t :=
  have lb (a : ℝ) (ha : 0.626 < a) (ea : a < 0.795) : 0.6 ≤ rad a :=
    le_sqrt_of_sq_le (by nlinarith only [ha,ea])
  have den := mul_le_mul (lb _ hu u') (lb _ hv v') (by norm_num)
    (le_trans (by norm_num) (lb _ hu u'))
  have ang : 0.25 < cos (2*π/5) :=
    by
      rw [mul_div_assoc,cos_two_mul,cos_pi_div_five]
      nlinarith only [show (2.2:ℝ) ≤ √5 by exact le_sqrt_of_sq_le (by norm_num)]
  have prod := mul_le_mul hu.le hv.le (by norm_num) (by linarith)
  lt_of_not_ge fun h =>
    have hc := ang.le.trans (cos_le_cos_of_nonneg_of_le_pi nn (by linarith [pi_pos]) h)
    by linarith only [hz,prod,eq,mul_le_mul hc den (by norm_num) (by linarith only [hc])]

theorem impossible (hy : admissible Y) (he : Eligible T q) (hc : Certified Y T q)
    (hd : degree Y i = 5) (sat : T.degree i = 2*degree Y i) : False :=
  have ⟨ψ,w,hp⟩ := coordinates (hy.2 i)
  let p := (neighbors Y i).orderEmbOfFin hd
  let e := Tuple.sort (fun i => ψ (Y (p i)))
  let f := fun i => p (e i)
  let φ := fun i => ψ (Y (f i))
  have inj : Function.Injective f := p.injective.comp e.injective
  have H (k) : Adj Y i (f k) := orderEmbOfFin_mem _ hd (e k)
  have nn := next_pos φ (Tuple.monotone_sort (fun i => ψ (Y (p i)))) (fun _ _ => w _ _)

  have h (k) : 2*π/5 < nextDist φ k :=
    have ne := inj.ne (step_ne k)
    have eq : cos (nextDist φ k) * (rad ⟪Y i,Y (f (step k))⟫*rad ⟪Y i,Y (f k)⟫) =
        ⟪Y (f (step k)),Y (f k)⟫-⟪Y i,Y (f (step k))⟫*⟪Y i,Y (f k)⟫ :=
      by rw [next_cos,hp _ _ (hy.2 (f (step k))) (hy.2 (f k)),prodAt,add_sub_cancel_left,mul_comm]
    gap (hc.isolated he sat (H _)) (hc.isolated he sat (H _))
      (hc.gaps.cap _ _ (mem_neighbors.mp (H _)).1.symm)
      (hc.gaps.cap _ _ (mem_neighbors.mp (H _)).1.symm)
      (hc.strict _ _ ne (hc.no_pair he sat (H _) (H _))) eq (nn k)
  have hs : (5:ℝ)*(2*π/5) < 2*π :=
    by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,total] using
      sum_lt_sum_of_nonempty (univ_nonempty (α := Fin 5)) (fun k _ => h k)
  by linarith only [hs]

end Five

theorem degree9 (ha : admissible Y) (he : Eligible T q) (hc : Certified Y T q)
    (hb : Budget Y T) (i : Label) : T.degree i ≤ 9 :=
  have h₁ := hc.lower i
  have h₂ := hb.upper i
  have h₃ := hb.localBound i
  have h₄ := hb.six i
  have h₅ := hb.seven i
  le_of_not_gt fun h => Five.impossible ha he hc (i := i) (by omega) (by omega)

end T22.Drawing
