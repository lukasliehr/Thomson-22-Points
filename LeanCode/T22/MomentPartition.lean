import T22.MomentPlans

/-! All box assignments in the 110 comparison inputs. -/
noncomputable section
namespace T22.Moment
open Endgame Census T22.Moment.Interval

def Remainders : Prop :=
  ∀ (r : Row) (a : Prescription r), a ∈ plans r → a.Remainder

theorem Remainders.originals (hc : Remainders) : Originals :=
  fun r s hs =>
    have h : s ∈ (plans r).map Prescription.source := (bind_orig r).symm ▸ hs
    let ⟨a,ha,e⟩ := List.mem_map.mp h
    e ▸ a.solve (hc r a ha)

theorem verified_domains (r : Row) (a : Prescription r) (_ : a ∈ plans r)
    (Y : Config) (s : State Y (graph r)) (hn : Drawing.Numerical Y)
    (he : Holds (marking r.mesh Y) a.source.rule) (k : Fin a.members.samples.n) :
    Covered (span a.word) (Y ∘ a.members.samples.order k) :=
  a.covers s hn.gaps he k

theorem finish (h : Remainders) (tests : ∀ Z : Config, Drawing.Tests Z)
    (r : Row) (Y : Config) (hst : State Y (graph r)) (hn : Drawing.Numerical Y)
    (hr : Realizes r.mesh Y) (c : Condition) (hc : c ∈ r.rules)
    (he : Holds (marking r.mesh Y) c) : ceiling < energy Y :=
  reused h.originals tests r Y hst hn hr c hc he

end T22.Moment
