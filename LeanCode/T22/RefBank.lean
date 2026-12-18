import T22.RefResidual

/-! The proof takes the signed terms of a Chebyshev remainder with
arbitrarily assigned monomials. Equal residuals after a permutation
of the variables use the same magnitude proof. The lookup code for
each orientation is stored separately from the proof of its rounded bill. -/

noncomputable section
namespace T22.Labelled.Residual

abbrev Bank := List (List Residual)

def empty : Residual := ⟨1,1,0,0,0,0,2^127,0⟩

def get (b : Bank) (i : ℕ) : Residual :=
  ((b.getD (i / 16) []).getD (i % 16) empty)

theorem every {α : Type} (f : α → Bool) (l : List α) (d : α)
    (hd : f d = true) (h : l.all f = true) (i : ℕ) : f (l.getD i d) = true :=
  if hi : i < l.length then
    by simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,Option.getD_some] using
      List.all_eq_true.mp h _ (List.getElem_mem hi)
  else by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), hd]

theorem get_ok (f : Residual → Bool) (hd : f empty = true) {b : Bank}
    (h : b.all (fun l => l.all f) = true) (i : ℕ) : f (get b i) = true :=
  every f _ empty hd (every (fun l => l.all f) b [] rfl h (i / 16)) (i % 16)

def chordLo (i j : Label) : ℕ :=
  match Reference.bands (min i j) (max i j) with
  | .contact => 738229963000564958
  | .sparse => 1533862299080103570
  | .single _ | .double _ _ => 1181392989472242325

theorem lo_eq (i j : Label) : (chordLo i j : ℝ) / 2^60 = (Reference.segment i j).dist.lo :=
  by unfold chordLo Reference.segment
     cases Reference.bands (min i j) (max i j) <;> simp [Reference.Band.segment,
       Reference.contactSeg,Reference.sparseSeg,Reference.singleSeg,Reference.doubleSeg]

end T22.Labelled.Residual
