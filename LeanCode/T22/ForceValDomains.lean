import T22.ForceValTotals
import T22.ForceValData
import T22.ForceCap

/-! Numerical values count exactly one occurrence of each sorted triple. -/
namespace T22.ForceVal
open Rank.TripleSum Finset
noncomputable section

def sortY (Y : Config) (o : I) (A : Finset I) := Y ∘ order o A
def cap (Y : Config) := ∀ i j, i ≠ j → gram Y i j ≤ 0.795

theorem cap_sorted {Y : Config} (hc : cap Y) (o : I) (A : Finset I) :
    cap (sortY Y o A) :=
  fun _ _ h => hc _ _ ((order o A).injective.ne h)

theorem high_score : 185.310453 < (high.income:ℝ)/(2^48*10^10) :=
  have h : high.income = 521602554850540320000000000 := by decide +kernel
  by norm_num [h]

theorem low_score : 185.287780 < (low.income:ℝ)/(2^48*10^10) :=
  have h : low.income = 521538736051185456359485440 := by decide +kernel
  by norm_num [h]

theorem seven_score : 185.289562 < (seven.income:ℝ)/(2^48*10^10) :=
  have h : seven.income = 521543751585309740000000000 := by decide +kernel
  by norm_num [h]

theorem box (Y : Config) (ha : admissible Y) (hc : cap Y) {i j : I} (h : i ≠ j) :
    (ForceBern.Span.mk (-1000) 795).contains (gram Y i j) := by
  have hmin : -1 ≤ gram Y i j := gram_lower ha i j
  norm_num [ForceBern.Span.contains]
  constructor <;> linarith only [hmin, hc i j h]

theorem outside (D : Data) {i j : I} (hi : i ≠ 0) (hj : j ≠ 0) :
    edge (D.classes i) (D.classes j) = 2 := by
  rw [edge, if_neg (show D.classes i ≠ 2 from kind_ne _ hi),
    if_neg (show D.classes j ≠ 2 from kind_ne _ hj)]

theorem low_domain {Y : Config} (ha : admissible Y) (hc : cap Y)
    (ht : ∀ j : I, 3 < j.val → gram Y 0 j ≤ 0.48) : low.domain Y := by
  intro i j h
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  by_cases hi : i = 0
  · by_cases he : j.val ≤ 3 <;>
      simp only [hi, Data.classes, edge, if_true, if_false,
        show low.d = 3 by rfl, kind, if_neg hj, he]
    · exact box Y ha hc hj.symm
    · change (ForceBern.Span.mk (-1000) 480).contains (gram Y 0 j)
      exact ⟨(box Y ha hc hj.symm).1, by
        norm_num
        linarith only [ht j (lt_of_not_ge he)]⟩
  · rw [outside low hi hj]
    exact box Y ha hc h.ne

theorem high_domain {Y : Config} (ha : admissible Y) (hc : cap Y)
    (ht : ∀ j : I, j ≠ 0 → j.val ≤ 8 → 0.45 ≤ gram Y 0 j) : high.domain Y := by
  intro i j h
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  by_cases hi : i = 0
  · by_cases he : j.val ≤ 8 <;>
      simp only [hi, Data.classes, edge, if_true, if_false,
        show high.d = 8 by rfl, kind, if_neg hj, he]
    · change (ForceBern.Span.mk 450 795).contains (gram Y 0 j)
      exact ⟨by
        norm_num
        linarith only [ht j hj he], (box Y ha hc hj.symm).2⟩
    · exact box Y ha hc hj.symm
  · rw [outside high hi hj]
    exact box Y ha hc h.ne

theorem low_sort {Y : Config} {o : I} {A : Finset I} (ho : o ∉ A) (hd : A.card = 3)
    (ht : ∀ j, j ≠ o → j ∉ A → gram Y o j ≤ 0.48) :
    ∀ j : I, 3 < j.val → gram (sortY Y o A) 0 j ≤ 0.48 := by
  intro j hj
  have e : order o A 0 = o := (pole_order _ _ _).mpr rfl
  have ex : ¬(order o A j = o ∨ order o A j ∈ A) :=
    fun h => hj.not_ge (hd ▸ (first_order ho j).mp h)
  simpa only [sortY, gram, Function.comp_apply, e] using
    ht (order o A j) (fun h => ex (.inl h)) (fun h => ex (.inr h))

theorem high_sort {Y : Config} {o : I} {A : Finset I} (ho : o ∉ A) (hd : A.card = 8)
    (ht : ∀ j ∈ A, 0.45 ≤ gram Y o j) :
    ∀ j : I, j ≠ 0 → j.val ≤ 8 → 0.45 ≤ gram (sortY Y o A) 0 j := by
  intro j hj hj'
  have e : order o A 0 = o := (pole_order _ _ _).mpr rfl
  have hm := ((first_order ho j).mpr (hd.symm ▸ hj')).resolve_left
    (fun f => hj ((pole_order o A j).mp f))
  simpa only [sortY, gram, Function.comp_apply, e] using ht (order o A j) hm

end
end T22.ForceVal

