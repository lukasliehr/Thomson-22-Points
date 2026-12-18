import T22.LocalStrongPackedRatio

/-! A segment carrying a chord supplies the weights for a whole selected block. -/
namespace T22.Packed

open scoped Classical
open Finset Function

noncomputable section

variable {m n : ℕ} {e : Fin m → Fin n}

theorem sum_extend (he : Injective e) (w f : Fin m → ℝ) (g : Fin n → ℝ) :
    ∑ j, extend e w (fun _ => 0) j * extend e f g j = ∑ i, w i * f i :=
  (Fintype.sum_of_injective e he (fun i => w i * f i) _
    (fun j hj => by simp only [extend_apply' _ _ j hj, zero_mul])
    (fun i => by simp only [he.extend_apply])).symm

variable {ι : Type} {b : ℕ → ι → ℤ} {s t : ℕ} {y : ι → ℝ}

theorem rounded_exact (z : ℤ) : Rounded z (((z : ℝ) / 2^26) / 1) := by
  simp only [div_one, Rounded, mul_div_cancel₀ _ (by norm_num : (2:ℝ)^26 ≠ 0)]
  exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩

theorem widen (h : Interpolation b s m y) (he : Injective e)
    (hi : ∀ i, (e i).val + t = i.val + s) :
    Nonempty (Interpolation b t n y) :=
  ⟨{
    weight := extend e h.weight (fun _ => 0)
    den := extend e h.den (fun _ => 1)
    num := fun j k => extend e (fun i => h.num i k)
      (fun l => (b (l.val + t) k : ℝ) / 2^26) j
    nonneg := fun j => if hj : j ∈ Set.range e then
      let ⟨i, ei⟩ := hj
      by simpa only [← ei, he.extend_apply] using h.nonneg i
      else by simp [extend_apply' _ _ j hj]
    pos := fun j => if hj : j ∈ Set.range e then
      let ⟨i, ei⟩ := hj
      by simpa only [← ei, he.extend_apply] using h.pos i
      else by simp [extend_apply' _ _ j hj]
    sum_pos := by simpa only [sum_extend he] using h.sum_pos
    rounded := fun j k => if hj : j ∈ Set.range e then
      let ⟨i, ei⟩ := hj
      by simpa only [← ei, he.extend_apply, hi] using h.rounded i k
      else by simpa only [extend_apply' _ _ j hj] using rounded_exact (b (j.val+t) k)
    repr := fun k => by simpa only [sum_extend he] using h.repr k
  }⟩

end
end T22.Packed
