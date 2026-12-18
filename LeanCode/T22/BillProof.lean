import T22.BillData

/-! The 98,282 branch inputs are split into retained graphs, vertex
certificates, and the remaining graph-dependent price tests. A request
for a price is valid only on this exact index and these graph bits. -/
namespace T22.Price.Dispatch
open CAP CAP.Enum Census
noncomputable section

def entry (i : ℕ) := test (split.row i) (tag i)
def segment (start n : ℕ) := allBelow (fun j => entry (Nat.add start j)) n

theorem join_segments {i a b : ℕ} (x : segment i a = true)
    (y : segment (i+a) b = true) : segment i (a+b) = true :=
  (allBelow_iff _ _).mpr fun j hj =>
    if h : j < a then (allBelow_iff _ _).mp x j h
    else
      have eq : Nat.add (i+a) (j-a) = Nat.add i j := by simp only [Nat.add_eq]; omega
      by simpa only [eq] using (allBelow_iff _ _).mp y (j-a) (by omega)

theorem close (h : segment 0 split.size = true) (u : Due)
    {Y : Config} {q : ℕ} (s : State Y q) (c : Compatible Y q) (hn : ¬Full Y q)
    (hm : split.has q) : weak.has q :=
  let ⟨i,hi,eq⟩ := hm
  have t : test q (tag i) = true :=
    eq ▸ (show entry i = true by simpa only [Nat.add_eq, Nat.zero_add] using (allBelow_iff _ _).mp h i hi)
  (through s t).elim
    (fun h' =>
      let ⟨w,hw⟩ := u i hi (Nat.beq_eq.mpr h')
      have ht := approved (q := q) (w := w) (eq ▸ hw)
      False.elim ((screen (admissible_stars s c hn) ht.stars ht.total
        (checked ht.rows s c)).exclude s.minimal.1 |>.not_ge s.bound))
    id

end
end T22.Price.Dispatch
