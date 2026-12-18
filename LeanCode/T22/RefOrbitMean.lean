import T22.RefOrbitLabels
import T22.LocalLabelledForms
import T22.RankMarkedSegment

/-! The average is over relabellings, with no coordinate symmetry assumption.
Each directed term can be moved to a representative before summation. -/
noncomputable section
namespace T22.WeakOrbit
open Finset Price.Stages Census Moment.Marked Labelled.Seal.Marked
open scoped RealInnerProductSpace

def mean (Y : Config) (f : Config → ℝ) := (∑ g : G, f (Y ∘ sample g)) / 24

theorem mean_move (Y : Config) (f : Config → ℝ) (h : G) :
    mean Y (fun X => f (X ∘ sample h)) = mean Y f := by
  have e (g : G) : (Y ∘ sample g) ∘ sample h = Y ∘ sample (right h g) :=
    funext fun i => congrArg Y (compose g h i).symm
  simp only [mean,e]
  exact congrArg (· / (24 : ℝ)) (Equiv.sum_comp (right h) (fun g => f (Y ∘ sample g)))

theorem mean_const (Y : Config) (a : ℝ) : mean Y (fun _ => a) = a := by
  simp [mean,G]

theorem mean_add (Y : Config) (f h : Config → ℝ) :
    mean Y (fun X => f X + h X) = mean Y f + mean Y h :=
  by rw [mean,sum_add_distrib,add_div]; rfl

theorem mean_sub (Y : Config) (f h : Config → ℝ) :
    mean Y (fun X => f X - h X) = mean Y f - mean Y h :=
  by rw [mean,sum_sub_distrib,sub_div]; rfl

theorem mean_mul (Y : Config) (a : ℝ) (f : Config → ℝ) :
    mean Y (fun X => a * f X) = a * mean Y f :=
  by rw [mean,←mul_sum,mean,mul_div_assoc]

theorem mean_list {α : Type} (Y : Config) (l : List α) (f : α → Config → ℝ) :
    mean Y (fun X => (l.map fun a => f a X).sum) = (l.map fun a => mean Y (f a)).sum := by
  induction l with
  | nil => simp [mean]
  | cons a t ih => simp only [List.map_cons,List.sum_cons,mean_add,ih]

theorem mean_mono {Y : Config} {f h : Config → ℝ}
    (e : ∀ g, f (Y ∘ sample g) ≤ h (Y ∘ sample g)) : mean Y f ≤ mean Y h :=
  div_le_div_of_nonneg_right (sum_le_sum (fun g _ => e g)) (by norm_num)

theorem mean_energy (Y : Config) : mean Y energy = energy Y :=
  have he (g : G) : energy (Y ∘ sample g) = energy Y :=
    energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, sample g, fun _ => rfl⟩
  calc
    _ = mean Y (fun _ => energy Y) := congrArg (· / (24:ℝ)) (sum_congr rfl (fun g _ => he g))
    _ = _ := mean_const _ _

def t (Y : Config) (e : Edge) : ℝ := ⟪Y e.1,Y e.2⟫

theorem first_sample {k : Fin 4} {Y : Config} (hf : First k Y) (g : G) :
    First k (Y ∘ sample g) := by
  refine ⟨?_,fun i hi x => hf.2 i hi ?_⟩
  · obtain ⟨a,b,h,ht,e⟩ := hf.1
    exact ⟨(sample g).symm a,(sample g).symm b,
      by rw [iso g]; simpa using h,
      by simpa using ht,
      by rw [(permutes g _ _).2]; simpa only [show action g = sample g by rfl,
        Equiv.apply_symm_apply] using e⟩
  · obtain ⟨a,b,h,ht,e⟩ := x
    exact ⟨sample g a,sample g b,((iso g a b).symm.trans h),ht,((permutes g a b).2.symm.trans e)⟩

def word (k : Fin 4) := Price.Wide.vectors k
structure Live (k : Fin 4) (Y : Config) : Prop extends Setup Y refCode (word k) where
  first : First k Y

variable {Y : Config} {k : Fin 4}
theorem live (hc : Context Y refCode) (hf : First k Y) : Live k Y :=
  ⟨⟨hc, Price.Wide.domain hc.s hc.c (Price.Wide.prior hf) (Price.Wide.orbit_guards k)⟩,hf⟩

theorem Live.shift (h : Live k Y) (g : G) : Live k (Y ∘ sample g) :=
  live (h.toContext.relabel (iso g)) (first_sample h.first g)

theorem Live.product (h : Live k Y) (i j : L) (e : i ≠ j) :
    ⟪Y i,Y j⟫ ∈ Set.Icc (segment (word k) i j).lo (segment (word k) i j).hi :=
  (lt_or_gt_of_ne e).elim (fun ij => h.domain i j ij)
    fun ji => by rw [real_inner_comm,segment_swap]; exact h.domain j i ji

end T22.WeakOrbit
