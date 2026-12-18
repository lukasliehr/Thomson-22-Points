import T22.PregraphResum

/-! A completed triangulation at the energy ceiling has at most
three vertices of degree four or seven combined. -/
noncomputable section
namespace T22.Pregraph

theorem bound (h : fixed.Checked) {Y : Config} {T : Drawing.Atlas} {q : ℕ}
    (he : Drawing.Eligible T q) (hc : Drawing.Certified Y T q)
    (hs : Census.State Y q) (hf : Price.Fan Y q) (cap : ∀ i, T.degree i ≤ 7) :
    T.fours + (Finset.univ.filter (fun i => T.degree i = 7)).card ≤ 3 :=
  Data.finish_mesh fixed ⟨Y,q,T,he,hc,hs,hf,cap⟩ fixed_ready h Data.wins rfl

end T22.Pregraph
#print axioms T22.Pregraph.bound
