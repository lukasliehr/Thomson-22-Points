import T22.LocalStrongOrdinary

/-! Every retained interval in both children of a split uses the same
graph and labelling. An ordinary forest proof has no angular hypotheses. -/
namespace T22.Strong.Ordinary
open Rank Rank.Labels Packed
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} {q tags : ℕ} {l u : Range}

theorem Contains.split (h : Contains q Y l u) (i j : Label) (k : ℕ) :
    Contains q Y l (setCut u i j k) ∨ Contains q Y (setCut l i j k) u :=
  (le_total ‖Y i-Y j‖ (Bern.grid 32 (Bern.tag q i j) k)).elim
    (fun hp => .inl fun a b ha =>
      ⟨(h a b ha).1, if he : a = i ∧ b = j then by
        simpa [setCut,he.1,he.2] using hp
      else by simpa only [setCut,Bool.and_eq_true,Nat.beq_eq,← Fin.ext_iff,if_neg he]
        using (h a b ha).2⟩)
    (fun hp => .inr fun a b ha =>
      ⟨if he : a = i ∧ b = j then by simpa [setCut,he.1,he.2] using hp
      else by simpa only [setCut,Bool.and_eq_true,Nat.beq_eq,← Fin.ext_iff,if_neg he]
        using (h a b ha).1, (h a b ha).2⟩)


theorem node_sound (hs : Census.State Y q) (hp : Price.Compatible Y q) (hf : Census.Full Y q)
    (ha : tagOk q tags = true) :
    ∀ (t : Node) (l u : Range), t.check tags l u = true →
       Contains q Y l u → 185.28753615 < energy Y
  | .leaf n w, _l, _u, ok, hr => leaf_sound hs hp hf ha hr (n := n) (w := w) ok
  | .cut i j k a b, l, u, ok, hr =>
    let z := Bool.and_eq_true_iff.mp ok
    (hr.split i j k).elim
      (node_sound hs hp hf ha a l (setCut u i j k) z.1)
      (node_sound hs hp hf ha b (setCut l i j k) u z.2)

theorem Witness.excludes (proof : Witness q) (hs : Census.State Y q)
    (hp : Price.Compatible Y q) (hf : Census.Full Y q) (hn : Bern.Nonedges Y q) :
    185.28753615 < energy Y :=
  let ⟨_,t,ha,ho⟩ := proof
  node_sound hs hp hf ha t start finish32 ho
    (fun _ _ => Bern.contains (Or.inl rfl) hs hp hf hn)

end
end T22.Strong.Ordinary
