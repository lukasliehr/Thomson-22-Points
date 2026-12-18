import T22.ChartCosts

/-! Incremental accounting for the ordinary weak graph table. Every
step carries the graph index appearing in the proved energy bound. -/
noncomputable section
namespace T22.Price.Wide

def ClosedAt (i : ℕ) : Prop :=
  ∀ Y, Moment.Marked.Context Y (Census.weak.row i) → ceiling < energy Y

def Owed (l : List ℕ) : Prop :=
  ∀ i r, (i,r) ∈ Stages.remaining → i ∉ l → ClosedAt i

inductive Accounted : List ℕ → Prop
  | nil : Accounted []
  | step {i : ℕ} {l : List ℕ} (hc : ClosedAt i) (hp : Accounted l) : Accounted (i::l)

theorem Accounted.get {l : List ℕ} (h : Accounted l) {i : ℕ} (hi : i ∈ l) : ClosedAt i := by
  induction h with
  | nil => simp at hi
  | step hs _ ih =>
    rcases List.mem_cons.mp hi with rfl|ha
    · exact hs
    · exact ih ha

theorem Accounted.finish {l : List ℕ} (h : Accounted l) (p : Owed l) : Remainders :=
  fun i r hr => if hi : i ∈ l then h.get hi else p i r hr hi

theorem Accounted.all {l : List ℕ} (h : Accounted l)
    (check : Stages.remaining.all (fun t => l.contains t.1) = true) : Remainders :=
  h.finish (fun _ _ hr hn => (hn (List.contains_iff_mem.mp (List.all_eq_true.mp check _ hr))).elim)

end T22.Price.Wide
