import T22.FaceMarkedSolved
import T22.MomentPlans

/-! The last nine meshes, using only the direct lower bounds from the
110 original cases. The other markings are transported through their
certified permutations. -/
noncomputable section
namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval

def AllSolved : Prop := ∀ (r : Row), ∀ a ∈ plans r, Solved a

variable {r : Row} {Y : Config}

theorem all_excluded (h : AllSolved) (hy : Context Y (graph r)) : ceiling < energy Y :=
  have hr := realizes (r := r) hy.s hy.weak
  let ⟨c,hc,he⟩ := hits (r := r) hr
  let ⟨s,hs,σ,hg,hm⟩ := reuse r c hc
  have ht : s ∈ (plans r).map Prescription.source := (bind_orig r).symm ▸ hs
  let ⟨a,ha,eq⟩ := List.mem_map.mp ht
  have hbase : Holds (marking r.mesh (Y ∘ σ)) a.source.rule :=
    eq.symm ▸ hm.pull he
  have e : congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
  (h r a ha (hy.relabel hg) hbase).trans_eq (energy_congruent e)

theorem reject_solved (h : AllSolved) (r : Row) (s : State Y (weak.row (index r)))
    (hB : Price.Compatible Y (weak.row (index r))) (f : Price.Fan Y (weak.row (index r)))
    (hn : ¬ Full Y (weak.row (index r))) : False :=
  have c : Context Y (graph r) :=
    (finalRecord r).2.1 ▸ (show Context Y (weak.row (index r)) from ⟨s,hB,f,hn⟩)
  (all_excluded (r:=r) h c).not_ge s.bound

end T22.Moment.Marked
