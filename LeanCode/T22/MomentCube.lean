import T22.MomentCubeSide

/-! A common proof for all 14,680 angular comparisons. Irrespective
of the proposed subdivisions, the exact same packed root is computed
from the three faces' common labels before any child is accepted. -/
noncomputable section
namespace T22.Moment.Cube
open Strong Rank Packed.Fast

theorem check_sound {L : Leaf} {q : ℕ} {i j k : Label} {t : CAP.Bernstein.Tree}
    (ha : Model.Accurate) (hl : Model.Lower) (hc : check L q i j k t = true)
    (x y z : ℝ) (hx : x ∈ Set.Icc (0.475:ℝ) 0.795)
    (hy : y ∈ Set.Icc (0.475:ℝ) 0.795) (hz : z ∈ Set.Icc (0.475:ℝ) 0.795) :
    0 ≤ L.cell q i j k x y z + L.cell q j k i z x y + L.cell q k i j y z x :=
  have e₀ : Args 0 (Model.unit x) (Model.unit y) (Model.unit z) x y z := ⟨rfl,rfl,rfl⟩
  have e₁ : Args 1 (Model.unit x) (Model.unit y) (Model.unit z) y z x := ⟨rfl,rfl,rfl⟩
  have e₂ : Args 2 (Model.unit x) (Model.unit y) (Model.unit z) z x y := ⟨rfl,rfl,rfl⟩
  have ev := (side_eval e₀ L q i j k).add
    ((side_eval e₂ L q j k i).add (side_eval e₁ L q k i j))
  have hp := ev.test hc (unit_abs hx) (unit_abs hy) (unit_abs hz)
  have he := hp.trans (add_le_add (approx_lower ha hl L q i j k hx hy hz)
    (add_le_add (approx_lower ha hl L q j k i hz hx hy) (approx_lower ha hl L q k i j hy hz hx)))
  (mul_nonneg_iff_of_pos_left (by norm_num [N] : (0:ℝ) < N)).mp
    (by simpa only [mul_add,add_assoc] using he)

end T22.Moment.Cube
