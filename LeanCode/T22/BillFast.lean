import T22.BillReady

/-! A price row can be bypassed by any checked analytic exclusion
on the same labelled state. The reference must still match in full. -/
namespace T22.Price.Dispatch
open CAP CAP.Enum Census

def FastDue : Prop := ∀ i < split.size, needs i = true →
    (∃ w, Valid (split.row i) w) ∨ (∀ Y, State Y (split.row i) → False)

theorem reduced (u : FastDue) {Y : Config} {q : ℕ} (s : State Y q)
    (c : Compatible Y q) (hn : ¬Full Y q) (hm : split.has q) : weak.has q :=
  let ⟨i,hi,eq⟩ := hm
  have h : segment 0 split.size = true := price0_98282
  have t : test q (tag i) = true :=
    eq ▸ (show entry i = true by simpa only [Nat.add_eq, Nat.zero_add] using (allBelow_iff _ _).mp h i hi)
  (through s t).elim
    (fun h' => (u i hi (Nat.beq_eq.mpr h')).elim
      (fun ⟨w,hw⟩ =>
        have ht := approved (q := q) (w := w) (eq ▸ hw)
        False.elim ((screen (admissible_stars s c hn) ht.stars ht.total
          (checked ht.rows s c)).exclude s.minimal.1 |>.not_ge s.bound))
      (fun z => (z Y (eq.symm ▸ s)).elim))
    id

end T22.Price.Dispatch
#print axioms T22.Price.Dispatch.reduced
