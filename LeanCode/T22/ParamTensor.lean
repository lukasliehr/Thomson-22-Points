import T22.ParamTensorLine

/-! Soundness of the degree-five trivariate comparison. A failed
coefficient test is replaced by two closed half-interval comparisons.
An accepted leaf never uses point samples or an unverified lower bound. -/
noncomputable section
namespace T22.Price.Chart.Tri
open CAP Finset
namespace Cut
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

theorem swap (u v : ℝ) (f : Input → Input → ℝ) :
    Fit.eval₁ u (fun a => Fit.eval₁ v (fun b => f a b)) =
      Fit.eval₁ v (fun b => Fit.eval₁ u (fun a => f a b)) := by
  simp only [Fit.eval₁,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def grid (s : ℕ) (p : Input → Input → ℕ) (x : ℕ) (u v t : ℝ) :=
  Fit.eval₁ u fun i => Fit.eval₁ v fun j => Fit.eval₁ t fun k => atSlot x (p i j+s*k.val)

theorem read_x (x : ℕ) (u v t : ℝ) :
    interp u v t (ofWord x) =
      grid 36 (fun b c => 6*b.val+c.val) x v t u := by
  unfold interp Fit.eval grid
  rw [swap u v]
  congr 1
  ext b
  rw [swap u t]
  congr 1
  ext c
  congr 1
  ext a
  simp only [atSlot,ofWord,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  rw [show 36*a.val+6*b.val+c.val = 6*b.val+c.val+36*a.val by omega]

theorem read_y (x : ℕ) (u v t : ℝ) :
    interp u v t (ofWord x) =
      grid 6 (fun a c => 36*a.val+c.val) x u t v := by
  unfold interp Fit.eval grid
  congr 1
  ext a
  rw [swap v t]
  congr 1
  ext c
  congr 1
  ext b
  simp only [atSlot,ofWord,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  rw [show 36*a.val+6*b.val+c.val = 36*a.val+c.val+6*b.val by omega]

theorem read_z (x : ℕ) (u v t : ℝ) :
    interp u v t (ofWord x) =
      grid 1 (fun a b => 36*a.val+6*b.val) x u v t := by
  simp only [interp,Fit.eval,grid,atSlot,ofWord,Int.cast_sub,Int.cast_natCast,Int.cast_pow,
    Int.cast_ofNat,one_mul]

abbrev unit := Set.Icc (0:ℝ) 1

theorem axis {s : ℕ} {p : Input → Input → ℕ} (hp : ∀ i j, Track s (p i j))
    (x : ℕ) {u v t : ℝ} (hu : u ∈ unit) (hv : v ∈ unit) (ht : t ∈ unit)
    (hc : ∀ r w, w ∈ unit → 0 ≤ grid s p (child r s x) u v w) :
    0 ≤ grid s p x u v t := by
  obtain ⟨r,w,hw,eq⟩ := halves_cover ht
  rw [←eq]
  exact (hc r w hw).trans (mono hu fun i => mono hv fun j => line (hp i j) x r w hw)

def Allowed (s : ℕ) := s = 36 ∨ s = 6 ∨ s = 1

theorem next_ok {s : ℕ} (h : Allowed s) : Allowed (next s) := by
  rcases h with rfl|rfl|rfl <;> unfold Allowed <;> decide

theorem halves_sound {s x : ℕ} (hs : Allowed s)
    (h : ∀ r, Nonneg (ofWord (child r s x))) : Nonneg (ofWord x) := by
  intro u v t hu hv ht
  rcases hs with rfl|rfl|rfl
  · rw [read_x]
    exact axis x_axis x hv ht hu fun r w hw => (h r w v t hw hv ht).trans_eq (read_x _ _ _ _)
  · rw [read_y]
    exact axis y_axis x hu ht hv fun r w hw => (h r u w t hu hw ht).trans_eq (read_y _ _ _ _)
  · rw [read_z]
    exact axis z_axis x hu hv ht fun r w hw => (h r u v w hu hv hw).trans_eq (read_z _ _ _ _)

theorem forced {α : Type} (v : ℕ) (g : ℕ → α) : frcN v g = g v := rfl

theorem split_ok {s x : ℕ} {test : ℕ → Bool} (h : split s x test = true) (r : Bool) :
    test (child r s x) = true := by
  simp only [split,forced,Bool.and_eq_true] at h
  cases r
  · exact h.1
  · exact h.2

theorem descend_ok (k : ℕ) {s x : ℕ} (hs : Allowed s) (h : descend k s x = true) :
    Nonneg (ofWord x) := by
  induction k generalizing s x with
  | zero => exact high_sound h
  | succ k ih =>
    change frcN x (fun u => high u || split s u (descend k (next s))) = true at h
    rw [forced,Bool.or_eq_true] at h
    exact h.elim high_sound fun he => halves_sound hs (fun r => ih (next_ok hs) (split_ok he r))

end Cut

theorem passes_sound {x : ℕ} (_hx : x < 2^(64*216)) (h : passes x = true) :
    Nonneg (ofWord x) :=
  Cut.descend_ok 21 (s := 36) (Or.inl rfl) h

end T22.Price.Chart.Tri
#print axioms T22.Price.Chart.Tri.passes_sound
