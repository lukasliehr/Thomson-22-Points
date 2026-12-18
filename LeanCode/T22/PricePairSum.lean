import T22.PriceRows

noncomputable section
namespace T22.Price.Stripe
open CAP CAP.Enum Finset Rank Rank.Labels Replay

variable {q : ℕ} {v : Label} {r : Row} {s : Finset Label}

theorem Matches.less (h : Matches q v r) {i j : ℕ} (hi : i < r.d) (hj : j < r.d) :
    r.atIndex j < r.atIndex i ↔ j < i :=
  ⟨fun e => lt_of_not_ge fun n => (lt_or_eq_of_le n).elim
    (fun k => (h.sorted _ _ k hj).not_gt e)
    (fun k => e.ne (congrArg r.atIndex k.symm)),fun e => h.sorted _ _ e hi⟩

theorem paid_eq (w : Record) (s : Finset Label) (h : Matches q v r) {i j : ℕ}
    (hi : i < r.d) (hj : j < r.d) :
    paid w (Replay.flags s) (r.atIndex j) (r.atIndex i) =
      if j < i then w.loss (r.atIndex j) (r.atIndex i) * (either (maskOf r s) i j:ℤ)
      else 0 := by
  simp only [paid,either, Replay.flags, marked_eq hi, marked_eq hj, Bool.and_eq_true, Nat.blt_eq,
    ← Fin.lt_def,h.less hi hj, Bool.or_eq_true,decide_eq_true_eq]
  by_cases e : r.atIndex j ∈ s <;> by_cases a : r.atIndex i ∈ s <;> simp [e,a]

theorem sum_loss (w : Record) (s : Finset Label) (h : Matches q v r) :
    (∑ i ∈ range r.d, ∑ j ∈ range i,
      w.loss (r.atIndex j) (r.atIndex i) * (either (maskOf r s) i j:ℤ)) =
      w.sumLoss q v s :=
  have idx (g : Label → ℤ) :
      ((neighborhood q v).map g).sum = ∑ j ∈ range r.d, g (r.atIndex j) :=
    (List.sum_toFinset _ (nodup q v)).symm.trans
      ((sum_congr (set_eq q v) fun _ _ => rfl).trans (h.sum g).symm)
  have cut (i : ℕ) (hi : i < r.d) : (range r.d).filter (fun j => j < i) = range i :=
    Finset.ext fun j => mem_filter.trans ((and_iff_right_of_imp
      (fun h : j < i => mem_range.mpr (h.trans hi))).trans mem_range.symm)
  calc
    _ = ∑ i ∈ range r.d, ∑ j ∈ range r.d, paid w (Replay.flags s) (r.atIndex j) (r.atIndex i) :=
      sum_congr rfl fun i hi =>
        calc
          _ = ∑ j ∈ range r.d, if j < i then w.loss (r.atIndex j) (r.atIndex i) *
              (either (maskOf r s) i j:ℤ) else 0 := by rw [← sum_filter,cut i (mem_range.mp hi)]
          _ = _ := sum_congr rfl fun j hj => (paid_eq w s h (mem_range.mp hi) (mem_range.mp hj)).symm
    _ = _ := by rw [← pair_total, sum_comm]; simp only [idx]

end T22.Price.Stripe
