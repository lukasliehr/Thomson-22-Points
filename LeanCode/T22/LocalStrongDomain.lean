import T22.LocalStrongTable
import T22.PriceActual

/-! C14. The same type selects the pair table in both forests, with
32 or 64 closed segments. The stronger nonedge cap is explicit. -/
namespace T22.Packed.Bern
open Finset Rank Rank.Labels Census
open scoped RealInnerProductSpace
noncomputable section

def tag (q : ℕ) (i j : Label) := if edge q i j then 0 else 1 + common q i j
def floor (c : ℕ) : ℝ := 2 * 475^2 * c / (1000 * (205 + 795*c)) - 1
def lo (t : ℕ) : ℝ := if t = 0 then 0.475 else floor (t-1)
def hi (t : ℕ) : ℝ := if t = 0 then 0.795 else if t = 1 then 0.115
    else if t = 2 then 0.435 else 0.470

def Nonedges (Y : Config) (q : ℕ) : Prop :=
  ∀ i j, i ≠ j → edge q i j = false → ⟪Y i,Y j⟫ ≤ 0.470

variable {Y : Config} {q m : ℕ}

private theorem cancel_count (n : ℕ) (t : ℝ) (ht : -1 ≤ t)
    (h : ((n:ℝ)*0.950)^2 ≤ (1+2*t+1)*(n*((205+795*n)/1000))) :
    floor n ≤ t :=
  (Nat.eq_zero_or_pos n).elim
    (fun e => by simpa only [e, floor, Nat.cast_zero, mul_zero, zero_div, zero_sub] using ht)
    (fun e =>
      have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr e
      have hd : 0 < 1000 * (205 + 795*(n:ℝ)) := by positivity
      (sub_le_iff_le_add).mpr ((div_le_iff₀ hd).mpr
        (le_of_mul_le_mul_left (by linarith only [h]) hn)))

theorem path (hy : admissible Y) (hm : Mesh Y q) (hf : Full Y q) (i j : Label) :
    floor (common q i j) ≤ ⟪Y i,Y j⟫ :=
  let W := neighbors q i ∩ neighbors q j
  have hl : W.card * (0.950 : ℝ) ≤ ⟪Y i + Y j, ∑ k ∈ W, Y k⟫ :=
    calc
      _ = ∑ _ ∈ W, (0.950:ℝ) := by simp
      _ ≤ _ := by
        rw [inner_sum]
        exact sum_le_sum fun k hk =>
          have h₁ := hf i k (mem_filter.mp (mem_inter.mp hk).1).2
          have h₂ := hf j k (mem_filter.mp (mem_inter.mp hk).2).2
          by rw [inner_add_left]; linarith only [h₁,h₂]
  have h1 := pow_le_pow_left₀ (show 0 ≤ W.card * (0.950 : ℝ) by positivity) hl 2
  have h2 := h1.trans ((inner_sq_le _ _).trans
    (mul_le_mul_of_nonneg_left (aggregate hy hm.cap W) (sq_nonneg _)))
  cancel_count _ _ (gram_lower hy i j)
    (by simpa only [norm_add_sq_real, hy.2, one_pow, W, common_card] using! h2)

theorem tag_lt (hp : Price.Compatible Y q) (hf : Full Y q) (i j : Label) : tag q i j < 9 :=
  have hs : neighbors q i ⊆ DrawingCounts.neighbors Y i :=
    fun k hk =>
      have e := (Price.neighbor _ _ _).mp hk
      DrawingCounts.mem_neighbors.mpr ⟨(Price.different e).symm,hf _ _ e⟩
  have ht : degree q i ≤ 7 :=
    (Price.degree_card _ _).symm.trans_le ((card_le_card hs).trans (hp.upper i))
  by unfold tag; split <;> have := common_le q i j <;> omega

theorem tag_domain (hs : State Y q) (hf : Full Y q) (hn : Nonedges Y q)
    {i j : Label} (hij : i < j) :
    lo (tag q i j) ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ hi (tag q i j) :=
  if he : edge q i j = true then by
    simpa only [tag,he,if_true,lo,hi] using And.intro (hf _ _ he) (hs.cap _ _ hij.ne)
  else
    have he' := Bool.eq_false_iff.mpr he
    have h₁ : lo (tag q i j) ≤ ⟪Y i,Y j⟫ := by
      simpa [lo,tag,he',Nat.add_comm] using path hs.minimal.1 hs.toMesh hf i j
    have h₂ : ⟪Y i,Y j⟫ ≤ hi (tag q i j) := by
      by_cases h0 : common q i j = 0
      · simpa [hi,tag,he',h0] using hs.gapZero _ _ hij he' h0
      by_cases h1 : common q i j = 1
      · simpa [hi,tag,he',h1] using hs.gapOne _ _ hij he' h1
      have ht : 2 < tag q i j := by simp [tag,he']; omega
      simpa [hi,show tag q i j ≠ 0 by omega,show tag q i j ≠ 1 by omega,ht.ne']
        using hn _ _ hij.ne he'
    ⟨h₁,h₂⟩

set_option maxHeartbeats 900000 in
private theorem endpoints {t : ℕ} (ht : t < 9) :
    ((left t:ℝ)/10^9)^2 ≤ 2-2*hi t ∧ 2-2*lo t ≤ ((right t:ℝ)/10^9)^2 ∧ 0 ≤ (right t:ℝ) := by
  interval_cases t <;> norm_num [left,right,lo,hi,floor]

theorem contains (hm : m = 32 ∨ m = 64) (hs : State Y q) (hp : Price.Compatible Y q)
    (hf : Full Y q) (hn : Nonedges Y q) {i j : Label} (hij : i < j) :
    grid m (tag q i j) 0 ≤ ‖Y i-Y j‖ ∧ ‖Y i-Y j‖ ≤ grid m (tag q i j) m :=
  let t := tag q i j
  have he := endpoints (tag_lt hp hf i j)
  have hb := tag_domain hs hf hn hij
  have hc : ‖Y i-Y j‖^2 = 2-2*⟪Y i,Y j⟫ := by
    rw [norm_sub_sq_real,hs.minimal.1.2,hs.minimal.1.2]; ring
  have hl : grid m t 0 = (left t:ℝ)/10^9 := by
    rcases hm with rfl|rfl <;> norm_num [grid,gridAt,endpoint,D] <;> ring
  have hu : grid m t m = (right t:ℝ)/10^9 := by
    rcases hm with rfl|rfl <;> norm_num [grid,gridAt,endpoint,D] <;> ring
  ⟨hl.trans_le (le_of_sq_le_sq (by linarith only [he.1,hb.2,hc]) (norm_nonneg _)),
    (le_of_sq_le_sq (by linarith only [he.2.1,hb.1,hc])
      (div_nonneg he.2.2 (by norm_num))).trans_eq hu.symm⟩

end
end T22.Packed.Bern
