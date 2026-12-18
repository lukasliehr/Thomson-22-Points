import T22.TightCountLimit
import T22.TightFitData
import T22.TightCntChamber
import T22.ForcePlainBridge

/-! Use the entire available energy margin. More of the allowance goes
to faces with two contacts, where the determinant boundary is active. -/
noncomputable section
namespace T22.TightCnt
open DrawingCounts ForceBern
def tunedRow : Row := {tight16 with
  loss0 := 180*2^49, loss1 := 126*2^49, loss2 := 700*2^49, loss3 := 125*2^49}

def tuned : Data := {rowTight with row := tunedRow}

theorem tuned_ready : tuned.Prepared :=
  ⟨preparedTight.mass, preparedTight.approx, preparedTight.deriv⟩

theorem tuned_margin : tunedRow.C ≤ 0 ∧ Drawing.Three.limit tunedRow 54 < tunedRow.L ∧
    Drawing.Three.limit tunedRow 60 < tunedRow.L := by decide +kernel

theorem count {Y : Config} (hc : tuned.Checked) (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (num : Drawing.Numerical Y) :
    nDeg Y 4 + nDeg Y 7 ≤ 3 :=
  have hd := valid_degrees num.poles hu
  have ⟨a⟩ := Drawing.geometry Y ha num.gaps hd num.noncrossing (num.cover hu)
    (Drawing.clear ha num.gaps) (Drawing.thin ha num.gaps)
  have hr := DrawingCounts.reduce hd _ hu (num.counts a.h hd a.K a.fac) (a.h.edge_common a.fac)
  have h := Data.sum_on_map tuned_ready hc ha hs (fun i j e => (num.gaps.cap i j e).le)
    a.h hd a.K a.fac hd.upper
  Drawing.Three.apply_row hd hr hu h tuned_margin

namespace Fit
abbrev J := Fin 5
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

theorem covers {x : Side} (h : x.allowed) : ∃ i, In i x.t ∧ side i x.t = x := by
  rcases x with ⟨e,t⟩
  cases e
  · norm_num [Side.allowed,box,Span.contains] at h
    by_cases h1 : 1000*t ≤ -631
    · exact ⟨0,by norm_num [In,span,Span.contains];exact ⟨h.1,h1⟩,rfl⟩
    by_cases h2 : 1000*t ≤ -262
    · exact ⟨1,by norm_num [In,span,Span.contains];exact ⟨le_of_not_ge h1,h2⟩,rfl⟩
    by_cases h3 : 1000*t ≤ 106
    · exact ⟨2,by change ((-262:ℤ):ℝ) ≤ 1000*t ∧ 1000*t ≤ ((106:ℤ):ℝ); norm_num; exact ⟨le_of_not_ge h2,h3⟩,rfl⟩
    exact ⟨3,by change ((106:ℤ):ℝ) ≤ 1000*t ∧ 1000*t ≤ ((475:ℤ):ℝ); norm_num; exact ⟨le_of_not_ge h3,h.2⟩,rfl⟩
  · exact ⟨4,h,rfl⟩

def Rates : Prop :=
  ∀ i : J, ∀ t : ℝ, In i t →
    poly (lower i) (coord i t) ≤ tuned.pair (side i t) ∧
      |poly (inv i) (coord i t) - (tuned.inv (key i)).approx (side i t)| ≤ (err i:ℝ)/2^56

def correction (i j : J) (x y z : ℝ) :=
  (z-x*y)*tuned.weight (side i x)*poly (inv j) (coord j y) -
    tuned.bound (key i) * ((tuned.inv (key j)).loss + (err j:ℝ)/2^56)

theorem rate_le (hr : Rates) {x y z : ℝ} {i j : J} (hi : In i x) (hj : In j y)
    (hd : 0 ≤ det x y z) (w : Bool) :
    correction i j x y z ≤ tuned.correction (side i x) (side j y) ⟨w,z⟩ := by
  have bound := ForceCross.scalar_product (ForcePlain.gram_abs (interval hi) hd)
    (tuned.bound_var (allowed hi)) (hr j _ hj).2
  unfold correction Data.correction
  simp only [side] at bound ⊢
  linarith only [bound]

end Fit
end T22.TightCnt
