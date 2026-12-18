import T22.RefStrongDeviation
import T22.RefStrongTail

noncomputable section
namespace T22.Labelled.Seal
open CAP.ThreePoint CAP.Wsos Real Finset
open scoped RealInnerProductSpace

theorem bonus_sum {q : ℕ} {Y : Config} (hs : Census.State Y q) (ha : Strong.Angles q Y)
    (p : Patches) : dsum3 (bonus q Y p) = 0 :=
  let f := deviation q Y p
  have h₁ : Strong.total f = 0 := deviation_sum hs ha p
  have h₂ : Strong.total (fun i j k => f j k i) = 0 := (Strong.cyclic f).trans h₁
  have h₃ : Strong.total (fun i j k => f k i j) = 0 :=
    (Strong.cyclic (fun i j k => f j k i)).trans h₂
  have ht (i j k : Label) : (if Distinct3 i j k then bonus q Y p i j k else 0) =
      f i j k + f j k i + f k i j :=
    if e : Distinct3 i j k then if_pos e
    else
      have hf : Strong.face q i j k = false := Bool.eq_false_iff.mpr fun he =>
        let ⟨h,h₃'⟩ := Bool.and_eq_true_iff.mp he
        let ⟨h₁',h₂'⟩ := Bool.and_eq_true_iff.mp h
        e ⟨Price.different h₁',Price.different h₂',Price.different h₃'⟩
      by simp only [if_neg e,f,deviation,face_cyclic q i j k,face_cyclic q j k i,
          hf,Bool.false_eq_true,if_false,zero_add]
  by simp only [dsum3,sum3,ht,sum_add_distrib]
     exact show Strong.total f + Strong.total (fun i j k => f j k i) +
        Strong.total (fun i j k => f k i j) = 0 by rw [h₁,h₂,h₃,zero_add,zero_add]

theorem bonus_first (q : ℕ) (Y : Config) (p : Patches) (i j k : Label) :
    bonus q Y p i j k = bonus q Y p j i k := by
  rw [bonus,bonus,swap_deviation q Y p i j k,swap_deviation q Y p j k i,swap_deviation q Y p k i j]
  ring

theorem bonus_last (q : ℕ) (Y : Config) (p : Patches) (i j k : Label) :
    bonus q Y p i j k = bonus q Y p i k j := by
  rw [bonus,bonus,swap_deviation q Y p i j k,swap_deviation q Y p j k i,swap_deviation q Y p k i j]
  ring

namespace Case
variable (g : Case)

def adjusted (Y : Config) (p : Patches) (i j k : Label) := g.credit i j k - bonus g.q Y p i j k

theorem same_lower {Y : Config} (hs : Census.State Y g.q) (ha : Strong.Angles g.q Y)
    (p : Patches) : dsum3 (g.adjusted Y p) = dsum3 g.credit :=
  have e : dsum3 (g.adjusted Y p) = dsum3 g.credit - dsum3 (bonus g.q Y p) :=
    by simp only [dsum3,sum3,adjusted,← sum_sub_distrib,ite_sub_ite,sub_zero]
  e.trans (by rw [bonus_sum hs ha,sub_zero])

def Bound (Y : Config) (p : Patches) (i j k : Label) : Prop :=
  g.adjusted Y p i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k

theorem common (Y : Config) (p : Patches) {i j k : Label} (h : Strong.face g.q i j k = false)
    (hc : g.TriGood Y i j k) : g.Bound Y p i j k :=
  by simpa only [TriGood,Bound,adjusted,bonus,deviation,face_cyclic g.q i j k,face_cyclic g.q j k i,
    h,Bool.false_eq_true,if_false,zero_add,sub_zero] using hc

end Case
end T22.Labelled.Seal
