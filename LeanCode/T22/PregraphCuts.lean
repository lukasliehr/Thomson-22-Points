import T22.PregraphFixed
import T22.PregraphFitData
import T22.PregraphChamber
import T22.PregraphRegion
import T22.ForcePlainBridge

/-! Two distinct applications of the overlapping side ranges.
Off the triangular faces the geometric determinant is the only
three-variable restriction used. -/
noncomputable section
namespace T22.Pregraph
open DrawingCounts ForceBern
namespace Data
open Finset
theorem weight_abs (D : Data) {x : Side} (h : x.allowed) : |D.weight x| ≤ D.bound x.e :=
  have hw : 0 < ForceBern.width (box x.e) := by cases x.e <;> decide
  have hh := (ForceBern.Span.param hw h).1
  have he : |x.normArg| ≤ 1 :=
    abs_le.mpr ⟨by unfold Side.normArg; linarith [hh.1], by unfold Side.normArg; linarith [hh.2]⟩
  (abs_sum_le_sum_abs (fun j => scale ((D.st x.e).getD j 0) * CAP.Wsos.tV x.normArg j) (range (D.st x.e).length)).trans (sum_le_sum fun j _ => (abs_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) (CAP.Wsos.abs_tV_le he j)))


end Data
namespace Fit
abbrev J := Fin 9
def side (i : J) (x : ℝ) : Side := ⟨key i,x⟩
def In (i : J) (x : ℝ) := (span i).contains x
theorem width (i : J) : 0 < ForceBern.width (span i) := by fin_cases i <;> decide

theorem allowed {i : J} {x : ℝ} (h : In i x) : (side i x).allowed := by
  fin_cases i <;> norm_num [In,side,Side.allowed,span,key,box,Span.contains] at h ⊢ <;>
    constructor <;> linarith only [h.1,h.2]

theorem interval {i : J} {x : ℝ} (h : In i x) : x ∈ Set.Icc (-1:ℝ) 0.795 := by
  have h' := allowed h
  unfold Side.allowed side box at h'
  dsimp only at h'
  split at h' <;> norm_num [Span.contains] at h' <;> constructor <;> linarith only [h'.1,h'.2]

def outside (i : Fin 4) : J := ⟨i.val,by omega⟩
def inside (i : Fin 2) : J := ⟨4+i.val,by omega⟩

theorem covers0 {x : ℝ} (h : (box false).contains x) : ∃ i, In (outside i) x := by
  norm_num [box,Span.contains] at h
  by_cases h1 : 1000*x ≤ -631
  · exact ⟨0,by norm_num [In,outside,span,Span.contains];exact ⟨h.1,h1⟩⟩
  by_cases h2 : 1000*x ≤ -262
  · exact ⟨1,by norm_num [In,outside,span,Span.contains];exact ⟨le_of_not_ge h1,h2⟩⟩
  by_cases h3 : 1000*x ≤ 106
  · exact ⟨2,by change ((-262:ℤ):ℝ) ≤ 1000*x ∧ 1000*x ≤ ((106:ℤ):ℝ); norm_num; exact ⟨le_of_not_ge h2,h3⟩⟩
  exact ⟨3,by change ((106:ℤ):ℝ) ≤ 1000*x ∧ 1000*x ≤ ((475:ℤ):ℝ); norm_num; exact ⟨le_of_not_ge h3,h.2⟩⟩

theorem covers1 {x : ℝ} (h : (box true).contains x) : ∃ i, In (inside i) x := by
  norm_num [box,Span.contains] at h
  by_cases h1 : 1000*x ≤ 555
  · exact ⟨0,by change ((334:ℤ):ℝ) ≤ 1000*x ∧ 1000*x ≤ ((555:ℤ):ℝ); norm_num; exact ⟨h.1,h1⟩⟩
  exact ⟨1,by change ((555:ℤ):ℝ) ≤ 1000*x ∧ 1000*x ≤ ((795:ℤ):ℝ); norm_num; exact ⟨le_of_not_ge h1,h.2⟩⟩

theorem s0 (i : Fin 4) (x : ℝ) : side (outside i) x = ⟨false,x⟩ := by fin_cases i <;> rfl
theorem s1 (i : Fin 2) (x : ℝ) : side (inside i) x = ⟨true,x⟩ := by fin_cases i <;> rfl

def Rates : Prop :=
  ∀ i : J, ∀ t : ℝ, In i t →
    poly (lower i) (coord i t) ≤ fixed.pair (side i t) ∧
      |poly (inv i) (coord i t) - (fixed.inv (key i)).approx (side i t)| ≤ (err i:ℝ)/2^56

def correction (i j : J) (x y z : ℝ) :=
  (z-x*y)*fixed.weight (side i x)*poly (inv j) (coord j y) -
    fixed.bound (key i) * ((fixed.inv (key j)).loss + (err j:ℝ)/2^56)

theorem rate_le (hr : Rates) {x y z : ℝ} {i j : J} (hi : In i x) (hj : In j y)
    (hd : 0 ≤ det x y z) (w : Bool) :
    correction i j x y z ≤ fixed.correction (side i x) (side j y) ⟨w,z⟩ := by
  have bound := ForceCross.scalar_product (ForcePlain.gram_abs (interval hi) hd)
    (fixed.weight_abs (allowed hi)) (hr j _ hj).2
  unfold correction Data.correction
  simp only [side] at bound ⊢
  linarith only [bound]

end Fit
end T22.Pregraph
