import T22.LocalRimAngles

/-! The physical box of each split is used only under its own event.
All eight localizing terms have the required sign there. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Moment Moment.Marked Strong
open scoped RealInnerProductSpace

def Inside (p : Option (Fin 3)) (j : Fin 3) (x : ℝ) :=
  (Code.window p j).1 / (1000000:ℝ) ≤ x ∧ x ≤ (Code.window p j).2 / (1000000:ℝ)

structure Live (p : Option (Fin 3)) (x y z : ℝ) : Prop where
  first : spot 0 1 p = place x y z
  second : spot 1 0 p = place y x z
  third : spot 2 0 p = place z x y
  i : Inside p 0 x
  j : Inside p 1 y
  k : Inside p 2 z

private theorem inside_full {x : ℝ} (j : Fin 3) (h : x ∈ Set.Icc (0.475:ℝ) 0.795) :
    Inside none j x := by norm_num [Inside,Code.window]; constructor <;> linarith only [h.1,h.2]
private theorem inside_weak {x : ℝ} (j : Fin 3) (h : x ∈ Set.Icc (0.334978:ℝ) 0.475) :
    Inside (some j) j x := by norm_num [Inside,Code.window]; constructor <;> linarith only [h.1,h.2]
private theorem inside_other {x : ℝ} {i j : Fin 3} (e : i ≠ j) (h : x ∈ Set.Icc (0.515:ℝ) 0.795) :
    Inside (some i) j x := by norm_num [Inside,Code.window,e]; constructor <;> linarith only [h.1,h.2]

variable {Y : Config} {q w : ℕ} {i j k : Label}

theorem live (s : Setup Y q w) (hf : face q i j k = true) :
    Live (split Y i j k) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ := by
  have ha := hf
  simp only [face,Bool.and_eq_true] at ha
  have ge {x : ℝ} (h : x ∈ Set.Icc (0.515:ℝ) 0.795) : ¬ x < 0.475 := by linarith only [h.1]
  unfold split
  split_ifs with h a b
  · have f := Rim.side s.s s.c.gaps hf h
    exact ⟨by simp [place,h,spot],by simp [place,ge f.ac,h,spot],by simp [place,ge f.bc,h,spot],
      inside_weak 0 f.ab,inside_other (by decide) f.ac,inside_other (by decide) f.bc⟩
  · have f := Rim.side s.s s.c.gaps ((reverse_face _ _ _ _).symm.trans hf) a
    have d : ⟪Y j,Y k⟫ ∈ Set.Icc (0.515:ℝ) 0.795 := (real_inner_comm (Y j) (Y k)) ▸ f.bc
    exact ⟨by simp [place,h,a,spot],by simp [place,a,spot],by simp [place,ge d,h,a,spot],
      inside_other (by decide) f.ac,inside_weak 1 f.ab,inside_other (by decide) d⟩
  · have f := Rim.side s.s s.c.gaps ((cyclic_face _ _ _ _).symm.trans hf) b
    have d : ⟪Y i,Y j⟫ ∈ Set.Icc (0.515:ℝ) 0.795 := (real_inner_comm (Y i) (Y j)) ▸ f.ac
    have e : ⟪Y i,Y k⟫ ∈ Set.Icc (0.515:ℝ) 0.795 := (real_inner_comm (Y i) (Y k)) ▸ f.bc
    exact ⟨by simp [place,h,a,b,spot],by simp [place,h,a,b,spot],by simp [place,b,spot],
      inside_other (by decide) d,inside_other (by decide) e,inside_weak 2 f.ab⟩
  · exact ⟨by simp [place,h,a,b,spot],by simp [place,h,a,b,spot],by simp [place,h,a,b,spot],
      inside_full 0 ⟨le_of_not_gt h,s.s.cap _ _ (Price.different ha.1.1)⟩,
      inside_full 1 ⟨le_of_not_gt a,s.s.cap _ _ (Price.different ha.1.2)⟩,
      inside_full 2 ⟨le_of_not_gt b,s.s.cap _ _ (Price.different ha.2)⟩⟩

namespace Code
variable (u : Vector3)

theorem sq_nn (h n start : ℕ) : 0 ≤ (sq h n start).atV u := by
  rw [sq,v_sum]
  exact Finset.sum_nonneg fun i _ => by rw [v_pow]; exact sq_nonneg _

theorem ends_nn (h : ℕ) (p : Option (Fin 3)) (j : Fin 3) (x : Code)
    (hx : Inside p j (x.atV u)) : 0 ≤ (ends h p j x).atV u := by
  have r₄ : (rat 4 1).atV u = 4 := by norm_num
  simp only [ends,v_add,v_mul,v_sub,r₄,v_pos u _ (by decide : 0 < 1000000),Nat.cast_ofNat]
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.1)) (sq_nn _ _ _ _))
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2)) (sq_nn _ _ _ _))

theorem v_plane (x y z : Code) :
    (plane x y z).atV u =
      Rank.Sides.det (0.817^2) (x.atV u) (y.atV u) (z.atV u) / (1-0.817^2)^3 := by
  norm_num [plane,move,Rank.Sides.det]
  ring

theorem cost_nn (h : ℕ) (p : Option (Fin 3)) (x y z : Code)
    (l : Live p (x.atV u) (y.atV u) (z.atV u))
    (d : 0 ≤ Rank.Sides.det (0.817^2) (x.atV u) (y.atV u) (z.atV u)/(1-0.817^2)^3) :
    0 ≤ (cost h p x y z).atV u := by
  unfold cost
  split
  · rw [v_zero]
  · simp only [v_add,v_mul,v_plane]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nn u _ _ _)
      (ends_nn u h p _ x l.i)) (ends_nn u h p _ y l.j)) (ends_nn u h p _ z l.k))
        (mul_nonneg (sq_nn u _ _ _) d)

end Code
end T22.Labelled.Seal.Marked
