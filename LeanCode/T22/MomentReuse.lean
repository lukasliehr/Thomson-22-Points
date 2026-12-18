import T22.MomentImages
import T22.Moment

/-! The 192 labelled rules require only the 110 original arithmetic
expansions. The transfer preserves every edge, moment prerequisite and
closed lower cut under a checked permutation. -/
noncomputable section
namespace T22.Moment
open Endgame Census

def Originals : Prop :=
  ∀ (r : Row) (a : Seed r), a ∈ originals r →
    ∃ s : Sheet, Valid a.result.receipt s ∧
      ∀ Y : Config, State Y (graph r) → Drawing.Numerical Y → Realizes r.mesh Y →
        Holds (marking r.mesh Y) a.rule →
          Model a.rule (marking r.mesh Y) a.result.receipt s Y

theorem reused (h : Originals) (tests : ∀ Z : Config, Drawing.Tests Z)
    (r : Row) (Y : Config) (hst : State Y (graph r)) (_hn : Drawing.Numerical Y)
    (hr : Realizes r.mesh Y) (c : Condition) (hc : c ∈ r.rules)
    (he : Holds (marking r.mesh Y) c) : ceiling < energy Y :=
  let ⟨a,ha,σ,hg,hm⟩ := reuse r c hc
  let ⟨_,hs,hmodel⟩ := h r a ha
  have ht := relabel_state hst hg
  have hy := ht.minimal.1
  have hu := tests _ hy (stationary_of_minimizes ht.minimal) ht.bound
  have hz := realizes (r := r) ht (relabel_nonempty (strict_mark (r := r) Y hr) hg)
  have he' := hm.pull he
  have hb := comparison a.result.valid hs hy he' (hmodel _ ht hu hz he')
  have eq : congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V, σ,fun _ => rfl⟩
  hb.trans_eq (energy_congruent eq)

end T22.Moment
