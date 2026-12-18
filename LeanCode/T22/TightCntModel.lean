import T22.TightCntData

/-! The root columns, the 26 zonal kernels and all ordered force corrections
on a contact graph read directly from the actual Gram entries. -/
noncomputable section
namespace T22.TightCnt
open T22.DrawingCounts
open Rank hiding gram
open T22.Rank.TripleSum T22.ForceLocal

open scoped Classical RealInnerProductSpace

def flag (Y : Config) (i j : I) := decide (j ∈ neighbors Y i)
def tag (Y : Config) (i j : I) : Side := ⟨flag Y i j, gram Y i j⟩
def Cap (Y : Config) : Prop := ∀ i j, i ≠ j → gram Y i j ≤ 0.795

theorem flag_diag (Y : Config) (i : I) : flag Y i i = false := by simp [flag,mem_neighbors]

theorem flag_swap (Y : Config) (i j : I) : flag Y i j = flag Y j i := by
  simp only [flag,mem_neighbors,show j ≠ i ↔ i ≠ j from ne_comm,real_inner_comm (Y j) (Y i)]

theorem tag_swap (Y : Config) (i j : I) : tag Y i j = tag Y j i :=
  congrArg₂ Side.mk (flag_swap _ _ _) (real_inner_comm _ _)

variable {Y : Config} {i j k : I}

theorem tag_allowed (ha : admissible Y) (hc : Cap Y) (h : i ≠ j) :
    (tag Y i j).allowed :=
  have hg : -1 ≤ gram Y i j := Force.gram_neg_one ha i j
  if hm : j ∈ neighbors Y i then
    have hl : 0.475 ≤ gram Y i j := (mem_neighbors.mp hm).2
    by
      simp only [tag,flag,decide_eq_true hm,Side.allowed]
      norm_num [box,ForceBern.Span.contains]
      constructor <;> linarith only [hl,hc i j h]
  else
    have hu : gram Y i j ≤ 0.475 :=
      le_of_not_ge (fun he => hm (mem_neighbors.mpr ⟨h.symm, he⟩))
    by
      simp only [tag,flag,decide_eq_false hm,Side.allowed]
      norm_num [box,ForceBern.Span.contains]
      constructor <;> linarith only [hg,hu]

theorem root_distance (ha : admissible Y) (i j : I) :
    Real.sqrt (2-2*(tag Y i j).t) = ‖Y i-Y j‖ :=
  have h : 2-2*(tag Y i j).t = ‖Y i-Y j‖^2 := by
    linarith only [show 1-‖Y i-Y j‖^2/2 = (tag Y i j).t from (Force.gram_chord ha i j).symm]
  (congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _))

namespace Data
variable (D : Data)

def weights (Y : Config) (i j : I) := D.weight (tag Y i j)
def columns (Y : Config) : FullRoots where
  count := 17
  rank := 25
  amp := fun i m r j => if i = j then 0 else D.amp m r (tag Y i j)

def corr (Y : Config) := (D.columns Y).S Y - mixedForce Y (D.weights Y)

theorem weights_swap (Y : Config) (i j : I) : D.weights Y i j = D.weights Y j i := by
  rw [weights,weights,tag_swap Y i j]

theorem root (Y : Config) (i j k : I) (h : i ≠ j) (h' : i ≠ k) :
    (D.columns Y).S Y i j k = D.kernel (tag Y i j) (tag Y i k) (tag Y j k) := by
  simp only [FullRoots.S,columns,if_neg h,if_neg h',kernel,tag]
  rfl

theorem zero (Y : Config) : rootConst (D.corr Y) = 0 := by
  simp [rootConst,corr,columns,mixedForce,FullRoots.S]

variable {D}

structure Inputs (D : Data) (Y : Config) : Prop where
  prep : D.Prepared
  adm : admissible Y
  cap : Cap Y

end Data
end T22.TightCnt
