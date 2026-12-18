import T22.MomentRouting

/-! Each reference fixes the averaging subgroup, the pair intervals,
the pricing coefficients and the signed lower bound. Their images under
the subgroup preserve the exact conditions in the rule. -/
noncomputable section
namespace T22.Moment.Interval
open Endgame Census

def Stable (r : Row) (c : Condition) (σ : Equiv.Perm Vertex) :=
  Iso (graph r) (graph r) σ ∧ Matches r σ c c

theorem id_stable (r : Row) (c : Condition) : Stable r c (Equiv.refl _) :=
  ⟨fun _ _ => rfl, List.Perm.refl _, List.Perm.refl _, List.Perm.refl _, rfl⟩

structure Group (r : Row) (c : Condition) where
  samples : Samples
  stable : ∀ k, Stable r c (samples.order k)

variable {r : Row} {c : Condition}

def alone (r : Row) (c : Condition) : Group r c :=
  ⟨⟨1, by decide, fun _ => Equiv.refl _⟩,fun _ => id_stable r c⟩

def twice {p : Equiv.Perm Vertex} (hp : Stable r c p) : Group r c :=
  ⟨⟨2, by decide, ![Equiv.refl _,p]⟩,
    by intro i; fin_cases i <;> first | exact id_stable r c | exact hp⟩

def four {p q t : Equiv.Perm Vertex} (hp : Stable r c p)
    (hq : Stable r c q) (ht : Stable r c t) : Group r c :=
  ⟨⟨4,by decide, ![Equiv.refl _,p,q,t]⟩,by
    intro i
    fin_cases i <;> first | exact id_stable r c | exact hp | exact hq | exact ht⟩

structure Prescription (r : Row) where
  source : Seed r
  word : ℕ
  verified : check r source.rule word = true
  members : Group r source.rule
  p : ℕ
  q : ℕ
  bits : ℕ
  degree : ℕ

theorem transported_gaps {Y : Config} (hg : Drawing.Gaps Y) (σ : Equiv.Perm Vertex) :
    Drawing.Gaps (Y ∘ σ) :=
  ⟨fun _ _ ne => hg.cap _ _ (σ.injective.ne ne),
   fun i j ne ht => (hg.one _ _ (σ.injective.ne ne) ht).trans_eq
      (Price.relabel_common Y σ i j).symm,
   fun i j ne ht => (hg.two _ _ (σ.injective.ne ne) ht).trans_eq
      (Price.relabel_common Y σ i j).symm⟩

namespace Prescription

variable {Y : Config}

theorem covers (a : Prescription r) (hs : State Y (graph r))
    (hg : Drawing.Gaps Y) (h : Holds (marking r.mesh Y) a.source.rule)
    (k : Fin a.members.samples.n) :
    Covered (span a.word) (Y ∘ a.members.samples.order k) :=
  let ⟨hi,hm⟩ := a.members.stable k
  certified (relabel_state hs hi) (transported_gaps hg _) (hm.pull h) a.verified

structure Data where
  blocks : List Block
  terms : ℕ → Term
  constant : ℝ
  residual : ℕ → ℝ

def sheet (a : Prescription r) (d : Data) : Sheet where
  samples := a.members.samples
  degree := a.degree
  spans := span a.word
  blocks := d.blocks
  p := a.p
  q := a.q
  priceScale := 2 * a.bits
  terms := d.terms
  constant := d.constant
  residual := d.residual

structure Identity (a : Prescription r) (d : Data) (Y : Config) : Prop where
  axes : ∀ i k, (d.terms i).event (Y ∘ a.members.samples.order k) →
    ∀ x ∈ (d.terms i).axes, x.Fits (Y ∘ a.members.samples.order k)
  localizers : ∀ k, ∀ B ∈ d.blocks, 0 ≤ B.weight (Y ∘ a.members.samples.order k)
  expansion : (a.sheet d).budget Y -
      penalty a.source.rule (marking r.mesh Y) a.p a.q / 2^(2*a.bits) =
      d.constant + dot d.residual ((a.sheet d).moment Y) 1 a.source.result.receipt.parts

def Remainder (a : Prescription r) : Prop :=
  ∃ d : Data, Valid a.source.result.receipt (a.sheet d) ∧
    ∀ Y, State Y (graph r) → Drawing.Numerical Y → Realizes r.mesh Y →
      Holds (marking r.mesh Y) a.source.rule → a.Identity d Y

theorem solve (a : Prescription r) (h : a.Remainder) :
    ∃ s : Sheet, Valid a.source.result.receipt s ∧
      ∀ Y : Config, State Y (graph r) → Drawing.Numerical Y → Realizes r.mesh Y →
        Holds (marking r.mesh Y) a.source.rule →
          Model a.source.rule (marking r.mesh Y) a.source.result.receipt s Y :=
  let ⟨d,hv,ht⟩ := h
  ⟨a.sheet d,hv,fun _ hs hn hr he =>
    let t := ht _ hs hn hr he
    ⟨a.covers hs hn.gaps he,t.axes,t.localizers,t.expansion⟩⟩

end Prescription
end T22.Moment.Interval
