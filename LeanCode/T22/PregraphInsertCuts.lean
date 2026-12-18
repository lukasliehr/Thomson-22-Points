import T22.PregraphInsertTable
import T22.PregraphCuts
import T22.PregraphInsertFitData
import T22.PregraphChamber
import T22.PregraphRegion
import T22.ForcePlainBridge

/-! Two distinct applications of the overlapping side ranges.
Off the triangular faces the geometric determinant is the only
three-variable restriction used. -/
noncomputable section
namespace T22.Pregraph.Insert
open DrawingCounts ForceBern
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
    poly (lower i) (coord i t) ≤ rowInsert.pair (side i t) ∧
      |poly (inv i) (coord i t) - (rowInsert.inv (key i)).approx (side i t)| ≤ (err i:ℝ)/2^56

def correction (i j : J) (x y z : ℝ) :=
  (z-x*y)*rowInsert.weight (side i x)*poly (inv j) (coord j y) -
    rowInsert.bound (key i) * ((rowInsert.inv (key j)).loss + (err j:ℝ)/2^56)

theorem rate_le (hr : Rates) {x y z : ℝ} {i j : J} (hi : In i x) (hj : In j y)
    (hd : 0 ≤ det x y z) (w : Bool) :
    correction i j x y z ≤ rowInsert.correction (side i x) (side j y) ⟨w,z⟩ := by
  have bound := ForceCross.scalar_product (ForcePlain.gram_abs (interval hi) hd)
    (rowInsert.weight_abs (allowed hi)) (hr j _ hj).2
  unfold correction Data.correction
  simp only [side] at bound ⊢
  linarith only [bound]

end Fit
end T22.Pregraph.Insert
