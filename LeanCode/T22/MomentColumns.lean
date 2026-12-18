import T22.MomentPartition
import T22.MomentExplicit

/-! It suffices to expand a fixed, explicit table of price columns.
This module is downstream of the graph-case verification. -/
noncomputable section
namespace T22.Moment
open T22.Moment.Interval Endgame Census

theorem degree_test : ∀ r : Row,
    (plans r).all (fun a => Nat.blt a.degree 20) = true
  | .r262 => by decide +kernel
  | .r264 => by decide +kernel
  | .r454 => by decide +kernel
  | .r455 => by decide +kernel
  | .r5997 => by decide +kernel
  | .r10154 => by decide +kernel
  | .r12272 => by decide +kernel
  | .r12279 => by decide +kernel
  | .r12280 => by decide +kernel

theorem price_net {r : Row} {a : Prescription r} (h : a ∈ plans r)
    (d : Prescription.Data) (Y : Config) :
    (a.sheet d).budget Y = Transform.net a d.blocks Y :=
  Transform.net_eq a (Nat.blt_eq.mp (List.all_eq_true.mp (degree_test r) a h)) d Y

def Expansions : Prop :=
  ∀ (r : Row) (a : Prescription r), a ∈ plans r →
    ∃ d : Prescription.Data, Valid a.source.result.receipt (a.sheet d) ∧
      ∀ Y : Config, State Y (graph r) → Drawing.Numerical Y → Realizes r.mesh Y →
        Holds (marking r.mesh Y) a.source.rule →
        (∀ i k, (d.terms i).event (Y ∘ a.members.samples.order k) →
          ∀ x ∈ (d.terms i).axes, x.Fits (Y ∘ a.members.samples.order k)) ∧
        (∀ k, ∀ B ∈ d.blocks, 0 ≤ B.weight (Y ∘ a.members.samples.order k)) ∧
        Transform.net a d.blocks Y - penalty a.source.rule (marking r.mesh Y)
          a.p a.q / 2^(2*a.bits) =
          d.constant + dot d.residual ((a.sheet d).moment Y) 1 a.source.result.receipt.parts

theorem Expansions.remainders (h : Expansions) : Remainders :=
  fun r a ha =>
    let ⟨d,hd,he⟩ := h r a ha
    ⟨d,hd,fun Y hs hn hr hc =>
      let ⟨h₁,h₂,h₃⟩ := he Y hs hn hr hc
      ⟨h₁,h₂,(congrArg (· - _) (price_net ha d Y)).trans h₃⟩⟩

end T22.Moment
