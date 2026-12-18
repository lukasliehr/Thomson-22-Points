import T22.PregraphRegion
import T22.FaceFlags
import T22.PriceDelaunay

/-! The root columns, the 26 zonal kernels and all ordered force corrections
on a completed mesh read directly from the actual Gram entries. -/
noncomputable section
namespace T22.Pregraph
open T22.DrawingCounts
open Rank hiding gram degree neighbors
open T22.Rank.TripleSum T22.ForceLocal

open scoped Classical RealInnerProductSpace

structure Frame where
  coords : Config
  q : ℕ
  T : Drawing.Atlas
  eligible : Drawing.Eligible T q
  certified : Drawing.Certified coords T q
  state : Census.State coords q
  fan : Price.Fan coords q
  seven : ∀ i, T.degree i ≤ 7

instance : CoeFun Frame (fun _ => Config) := ⟨Frame.coords⟩

def neighbors (Y : Frame) (i : I) := Rank.neighbors Y.q i
def degree (Y : Frame) (i : I) := (neighbors Y i).card
def sumDeg (Y : Frame) := ∑ i, degree Y i
def wedges (Y : Frame) := ∑ i, (degree Y i).choose 2
def flag (Y : Frame) (i j : I) := Rank.Labels.edge Y.q i j
def tag (Y : Frame) (i j : I) : Side := ⟨flag Y i j, gram Y i j⟩
def Cap (Y : Frame) : Prop := ∀ i j, i ≠ j → gram Y i j ≤ 0.795

theorem flag_diag (Y : Frame) (i : I) : flag Y i i = false := Rank.edge_diag _ _

theorem flag_swap (Y : Frame) (i j : I) : flag Y i j = flag Y j i := Rank.edge_swap _ _ _

theorem tag_swap (Y : Frame) (i j : I) : tag Y i j = tag Y j i :=
  congrArg₂ Side.mk (flag_swap _ _ _) (real_inner_comm _ _)

variable {Y : Frame} {i j k : I}

theorem tag_allowed (ha : admissible Y) (hc : Cap Y) (h : i ≠ j) :
    (tag Y i j).allowed :=
  have hg : -1 ≤ gram Y i j := Force.gram_neg_one ha i j
  if hm : flag Y i j then
    have hl : 0.334978 ≤ gram Y i j := Y.state.edgeLo i j hm
    by
      simp only [tag,hm,Side.allowed]
      norm_num [box,ForceBern.Span.contains]
      constructor <;> linarith only [hl,hc i j h]
  else
    have hu : gram Y i j ≤ 0.475 := le_of_not_ge fun he => hm (Y.state.includes i j h he)
    by
      simp only [tag,Bool.eq_false_iff.mpr hm,Side.allowed]
      norm_num [box,ForceBern.Span.contains]
      constructor <;> linarith only [hg,hu]

theorem degree_eq (Y : Frame) (i : I) : degree Y i = Y.T.degree i :=
  (Price.degree_card _ i).trans (Y.eligible.encode.degree i)

structure Degrees (Y : Frame) : Prop where
  lower (i : I) : 4 ≤ degree Y i
  upper (i : I) : degree Y i ≤ 7

theorem Frame.bounds (Y : Frame) : Degrees Y :=
  ⟨fun i => (Y.eligible.deg i).1.trans_eq (degree_eq Y i).symm,
   fun i => (degree_eq Y i).trans_le (Y.seven i)⟩

theorem Frame.twice (Y : Frame) : sumDeg Y = 2*60 :=
  (Finset.sum_congr rfl (fun i _ => degree_eq Y i)).trans Y.eligible.darts

theorem root_distance (ha : admissible Y) (i j : I) :
    Real.sqrt (2-2*(tag Y i j).t) = ‖Y i-Y j‖ :=
  have h : 2-2*(tag Y i j).t = ‖Y i-Y j‖^2 := by
    linarith only [show 1-‖Y i-Y j‖^2/2 = (tag Y i j).t from (Force.gram_chord ha i j).symm]
  (congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _))

namespace Data
variable (D : Data)

def weights (Y : Frame) (i j : I) := D.weight (tag Y i j)
def columns (Y : Frame) : FullRoots where
  count := 17
  rank := 25
  amp := fun i m r j => if i = j then 0 else D.amp m r (tag Y i j)

def corr (Y : Frame) := (D.columns Y).S Y - mixedForce Y (D.weights Y)

theorem weights_swap (Y : Frame) (i j : I) : D.weights Y i j = D.weights Y j i := by
  rw [weights,weights,tag_swap Y i j]

theorem root (Y : Frame) (i j k : I) (h : i ≠ j) (h' : i ≠ k) :
    (D.columns Y).S Y i j k = D.kernel (tag Y i j) (tag Y i k) (tag Y j k) := by
  simp only [FullRoots.S,columns,if_neg h,if_neg h',kernel,tag]
  rfl

theorem zero (Y : Frame) : rootConst (D.corr Y) = 0 := by
  simp [rootConst,corr,columns,mixedForce,FullRoots.S]

variable {D}

structure Inputs (D : Data) (Y : Frame) : Prop where
  prep : D.Prepared
  adm : admissible Y
  cap : Cap Y

end Data
end T22.Pregraph
