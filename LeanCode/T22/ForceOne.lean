import T22.ForceCap
import T22.ForceJoin4
import T22.ForceJoin5
import T22.ForceJoin6
import T22.ForceJoin7
import T22.ForceJoin8
import T22.ForceJoin9
import T22.ForceJoin10
import T22.ForceJoin11
import T22.ForceJoin12
import T22.ForceJoin13

/-! C06. Ten adjacent closed bands exclude zero common contacts. -/
namespace T22.Force
open DrawingCounts

private theorem split {a b c x : ℝ} (h : x ∈ Set.Icc a c)
    {P : Prop} (h₁ : x ∈ Set.Icc a b → P) (h₂ : x ∈ Set.Icc b c → P) : P :=
  (le_total x b).elim (fun q => h₁ ⟨h.1, q⟩) (fun q => h₂ ⟨q,h.2⟩)

theorem one {Y : Config} (hy : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) : One Y :=
  fun i j hij ht =>
  have h : gram Y i j ∈ Set.Icc (23/200:ℝ) (313/500) := by
    simpa only [show (0.115:ℝ) = 23/200 by norm_num, show (0.626:ℝ) = 313/500 by norm_num] using ht
  have go {l h d e : ℝ} (r : Row l h d e) (hd : d = 0.475) (he : e = 0.795)
      (t : gram Y i j ∈ Set.Icc l h) : 1 ≤ common Y i j :=
    incidence hy hs hu (cap hy hs hu) hij t (hd ▸ he ▸ r)
  split h (go Sign4.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign5.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign6.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign7.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign8.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign9.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign10.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign11.result (by norm_num) (by norm_num)) fun h =>
  split h (go Sign12.result (by norm_num) (by norm_num)) fun h =>
  go Sign13.result (by norm_num) (by norm_num) h

theorem gaps {Y : Config} (hy : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (htwo : Two Y) : Drawing.Gaps Y :=
  gaps_of (cap hy hs hu) (one hy hs hu) htwo

end T22.Force
#print axioms T22.Force.one
