import T22.Evidence

/-! The analytic composition. Start at a true minimizer and keep the
same configuration and labelling through both branches. -/
noncomputable section
namespace T22.Census
variable {Y : Config} {q : ℕ} {s : ℝ}

theorem Certificates.finish (p : Certificates) (hs : Candidate s) (h : State Y q)
    (hb : Price.Compatible Y q) (fan : Price.Fan Y q)
    (eligible : Price.MeshGate.Eligible 3 q)
    (ten : (∑ i, (Price.actual Y q i).card) ≤ 10) (m : split.has q) : congruent Y (P s) :=
  have st := stationary_of_minimizes h.minimal
  have num := p.contacts Y h.minimal.1 st h.bound
  have full : Full Y q := Classical.byContradiction fun hn =>
    have hw := p.direct h hb hn eligible m
    have diff : ∀ r, q ≠ weak.row (index r) :=
      fun r e => Moment.Marked.reject_solved p.marked r (e ▸ h) (e ▸ hb) (e ▸ fan) (e ▸ hn)
    have cap := p.contactCount h.minimal.1 st h.bound num
    (p.weakBounds Y q h hb fan hn hw diff cap eligible ten).not_ge h.bound
  have eq : q = split.row 63626 := Classical.byContradiction fun ne =>
    have hn := h.nonedges full num.crossing
    have hl := p.allContact h full num.crossing eligible m ne
    have k := last_strong p.exception h hb full hn (p.forest h hb full hn hl)
    (Strong.strong_sound p.strong p.contacts Y q h hb full k).not_ge h.bound
  reference_case p.comparison hs (eq.trans refRecord ▸ h) (eq.trans refRecord ▸ full)

theorem Certificates.classify (p : Certificates) (hs : Candidate s) (hm : minimizes Y) :
    congruent Y (P s) :=
  have hu := (hm.2 _ hs.valid).trans hs.sublevel.le
  have ⟨a,T,he,hc,bd,sign,stack⟩ := Split.completed_signed hm.1 (stationary_of_minimizes hm)
    hu (p.contacts Y)
  have self : Iso a a (Equiv.refl _) := fun _ _ => rfl
  have base : State Y a := prepare hm hu he hc self
  have ho : Rank.Scalar.net a ≤ 0 := scalar_nonpositive base
  have cap := p.degreeCap base he hc bd sign
  have count := p.degreeCount base he hc bd sign
  let ⟨_,hg,σ,hi⟩ := p.census T a he stack
    cap ((Nat.le_add_right _ _).trans count) count ho
  have state := prepare hm hu he hc hi
  have hb := Price.compatible he hc bd hi
  have live := Price.MeshGate.of_relabel he cap count hi
  have ten := p.inserted base he hc bd sign hi
  have hr := p.first state live hg
  have hl := p.second state hb live hr
  unlabel (σ := σ) (p.finish hs state hb (Price.fan he sign hi) live ten hl)

theorem Certificates.optimal (p : Certificates) (hs : Candidate s) : Optimal s :=
  optimal_of_minimizers hs fun _ => p.classify hs

#print axioms Certificates.classify
#print axioms Certificates.optimal
end T22.Census
