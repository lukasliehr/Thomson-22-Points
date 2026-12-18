import T22.ParamPoleCases
import T22.ParamSevenAccount
import T22.ParamSevenTotals
import T22.ParamSevenScalar
import T22.SevenOrdinary
import T22.FaceSeven
import T22.FaceDegree8
import T22.PriceCompatible

/-! Eliminate eight spokes in the completed mesh. The angular transfer
is used only in triples containing the pole and two of its neighbors.
All other triples use the ordinary three-class comparison. -/
noncomputable section
namespace T22.Seven
open Rank.TripleSum Finset
set_option maxHeartbeats 1800000

variable {Y : Config} (m : Mesh Y) (ha : admissible Y) (hc : ForceVal.cap Y)

include m ha hc in
theorem test (i j k : I) (h : i < j) (g : j < k) :
    0 ≤ eight.slack (eight.classes i) (eight.classes j) (eight.classes k)
      (gram Y i j) (gram Y i k) (gram Y j k) + added m i j k := by
  have y : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have z : k ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt g)
  have width (a b : I) (ne : a ≠ b) : (eight.spans 2).contains (gram Y a b) :=
    ForceVal.box Y ha hc ne
  have selected (a : I) (e : a ≠ 0) (hu : a.val ≤ 8) :
      (eight.spans 0).contains (gram Y 0 a) := by
    have hp : 0.334 ≤ gram Y 0 a := m.inside a e hu
    change (ForceBern.Span.mk 334 795).contains (gram Y 0 a)
    norm_num [ForceBern.Span.contains]
    constructor <;> linarith only [hp,hc 0 a e.symm]
  have remaining (a : I) (_e : a ≠ 0) (hu : 8 < a.val) :
      (eight.spans 1).contains (gram Y 0 a) := by
    have hp : gram Y 0 a ≤ 0.475 := m.outside a hu
    change (ForceBern.Span.mk (-1000) 475).contains (gram Y 0 a)
    norm_num [ForceBern.Span.contains]
    constructor <;> linarith only [hp,ForceVal.gram_lower ha 0 a]
  have cl (a : I) (e : a ≠ 0) : eight.classes a = if a.val ≤ 8 then 0 else 1 := by
    rw [ForceVal.Data.classes,ForceVal.kind,if_neg e]
    rfl
  by_cases hi : i = 0
  · subst i
    have hz : eight.classes 0 = 2 := ForceVal.kind_zero _
    rw [hz,cl j y,cl k z]
    by_cases b : k.val ≤ 8
    · have a : j.val ≤ 8 := le_trans (show j.val ≤ k.val from g.le) b
      have hlink : (j,k) ∈ links := mem_filter.mpr ⟨mem_univ _,g,y,b⟩
      rw [if_pos a,if_pos b,added,if_pos ⟨rfl,hlink⟩]
      exact Pole.both m ha hc hlink
    · have hlink : (j,k) ∉ links := fun e => b (mem_filter.mp e).2.2.2
      rw [if_neg b,added,if_neg (fun t : (0:I) = 0 ∧ (j,k) ∈ links => hlink t.2),add_zero]
      by_cases a : j.val ≤ 8
      · rw [if_pos a]
        exact other1 Y ha 0 j k (selected j y a) (remaining k z (lt_of_not_ge b)) (width j k g.ne)
      · rw [if_neg a]
        exact other2 Y ha 0 j k (remaining j y (lt_of_not_ge a)) (remaining k z (lt_of_not_ge b))
          (width j k g.ne)
  · rw [added,if_neg (fun a => hi a.1),add_zero]
    rw [eight.ordinary (a := eight.classes i) (b := eight.classes j) (c := eight.classes k)
      (ForceVal.kind_ne _ hi) (ForceVal.kind_ne _ y) (ForceVal.kind_ne _ z)]
    exact other3 Y ha i j k (width i j h.ne) (width i k (h.trans g).ne) (width j k g.ne)

include m ha hc in
theorem excluded (hs : Stationary Y) : 185.28753615 < energy Y :=
  bound.trans_le (eight.price_lower Y radial ForceVal.Data.high_balance ha hs
    (nonpositive m) rfl (test m ha hc) hc)

theorem impossible {q : ℕ} (s : Census.State Y q) (c : Price.Compatible Y q) (f : Price.Fan Y q)
    (k : Rank.Label) (d : Rank.degree q k = 8) : False := by
  obtain ⟨σ,⟨M⟩⟩ := mesh_of_degree8 s c f k d
  have e := ForceVal.conj Y σ
  have h := excluded M (admissible_congruent e s.minimal.1)
    (fun i j ne => (s.strict _ _ (σ.injective.ne ne)).le)
    (ForceVal.stationarity (stationary_of_minimizes s.minimal) σ)
  exact s.bound.not_gt (h.trans_eq (energy_congruent e))

end T22.Seven

namespace T22.Drawing

theorem degree7 {Y : Config} {T : Atlas} {q : ℕ} (h : Census.State Y q)
    (he : Eligible T q) (hc : Certified Y T q) (hb : Budget Y T) (sg : Signed Y T)
    (k : Label) : T.degree k ≤ 7 := by
  have upper := degree8 h he hc hb sg k
  by_contra! bad
  have iso : Census.Iso q q (Equiv.refl _) := fun _ _ => rfl
  have c : Price.Compatible Y q := Price.compatible he hc hb iso
  have f : Price.Fan Y q := Price.fan he sg iso
  exact Seven.impossible h c f k ((he.encode.degree k).trans (by omega))

end T22.Drawing
#print axioms T22.Drawing.degree7
