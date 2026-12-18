import T22.RefGateSum

/-! Lower bounds for the aggregate signed scalar gate fees. Each
insertion mask is checked separately at the nonedge. Packed incidence
balance cancels all debits on the corresponding unordered mesh edges. -/
noncomputable section
namespace T22.Labelled.Seal.Gates
open Rank.Labels Finset

def valid (g : Gates) (p : Plan) : Bool :=
  (allPairs fun i j => if i < j then decide (g.localCheck p i j) else true) &&
  decide (g.value p packed = 0)

theorem nonneg (g : Gates) (p : Plan) {Y : Config}
    (s : Moment.Marked.Setup Y g.q g.word) (h : g.valid p = true) :
    0 ≤ ∑ i, ∑ j, if i < j then g.cost i j (mode Y g.q i j) else 0 :=
  let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hl (i j : Label) (e : i < j) : g.localCheck p i j :=
    of_decide_eq_true ((if_pos e).symm.trans (allPairs_sound h₁ i j))
  have hc := g.cancel p (of_decide_eq_true h₂) (g.state Y)
  have hv := (g.value_eq p (g.state Y)).symm.trans hc
  have hp (i j : Label) :
      0 ≤ (if i < j then g.cost i j (mode Y g.q i j) else 0) +
        (if i < j then g.charge p (g.state Y) i j else 0) :=
    if e : i < j then by simpa only [if_pos e] using g.local_nonneg p s e (hl i j e)
    else by simp [e]
  have ht := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => hp i j
  by simpa only [sum_add_distrib,hv,add_zero] using ht

end T22.Labelled.Seal.Gates
