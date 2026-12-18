import T22.RankTable

/-! Star convolution. Each actual marked edge is charged at both ends.
The Bellman inequalities allow any downward relaxation of the local stars.
A potential is needed only on reachable count states. -/
noncomputable section
namespace T22.Rank.Star
open Finset Labels

abbrev Marking := Label → Finset Label

def allowed (q : ℕ) (i : Label) (s : Finset Label) : Prop :=
  let r := s.card
  let d := degree q i - r
  s ⊆ neighbors q i ∧ (∀ j ∈ s, degree q j ≠ 4) ∧
    4 ≤ d ∧ d ≤ 7 ∧ r ≤ d ∧ (d = 7 → r ≤ 1) ∧ (d = 6 → r ≤ 3) ∧
    ∀ j ∈ s, ∀ k ∈ s, edge q j k = false

def extreme (q : ℕ) (i : Label) (s : Finset Label) : ℕ :=
  let d := degree q i - s.card
  if d = 4 ∨ d = 7 then 1 else 0

def complete (w l : ℕ) : Prop := w ≤ 12 ∧ w % 2 = 0 ∧ l ≤ 5 ∧ (w ≤ 2 → l ≤ 4)

structure Valid (q : ℕ) (W : Marking) : Prop where
  symm : ∀ i j, j ∈ W i ↔ i ∈ W j
  localChoice : ∀ i, allowed q i (W i)
  counts : complete (∑ i, (W i).card) (∑ i, extreme q i (W i))

def part {R : Type} [AddCommMonoid R] (f : Label → R) (n : ℕ) :=
  ∑ k ∈ range n, f (vertex k)

theorem part_eq {R : Type} [AddCommMonoid R] (f : Label → R) :
    part f 22 = ∑ i, f i := by
  simpa [part, vertex, Nat.mod_eq_of_lt (Fin.isLt _)] using!
    (Fin.sum_univ_eq_sum_range (fun k => f (vertex k)) 22).symm

theorem part_mono (f : Label → ℕ) {n : ℕ} (hn : n ≤ 22) : part f n ≤ ∑ i, f i :=
  (sum_le_sum_of_subset_of_nonneg (f := fun k => f (vertex k)) (range_mono hn)
    (fun _ _ _ => Nat.zero_le _)).trans_eq (part_eq f)

theorem part_succ {R : Type} [AddCommMonoid R] (f : Label → R) (n : ℕ) :
    part f (n+1) = part f n + f (vertex n) := sum_range_succ _ _

abbrev Cost := Label → Finset Label → ℝ
abbrev Potential := ℕ → ℕ → ℕ → ℝ

structure Certificate (q : ℕ) (cost : Cost) (p : Potential) (lower : ℝ) : Prop where
  start : p 0 0 0 ≤ 0
  step : ∀ n < 22, ∀ (s : Finset Label), allowed q (vertex n) s →
    ∀ w l, w + s.card ≤ 12 → l + extreme q (vertex n) s ≤ 5 →
      p (n+1) (w + s.card) (l + extreme q (vertex n) s) ≤ p n w l + cost (vertex n) s
  finish : ∀ w l, complete w l → lower ≤ p 22 w l

variable {q : ℕ} {W : Marking} {cost : Cost} {p : Potential} {lower : ℝ}

theorem Certificate.bound (h : Certificate q cost p lower) (hw : Valid q W) :
    lower ≤ ∑ i, cost i (W i) :=
  let count := fun i => (W i).card
  let hit := fun i => extreme q i (W i)
  let price := fun i => cost i (W i)
  have step (n : ℕ) (hn : n ≤ 22) : p n (part count n) (part hit n) ≤ part price n := by
    induction n with
    | zero => simpa [part] using h.start
    | succ n ih =>
      have h1 := (part_mono count hn).trans hw.counts.1
      have h2 := (part_mono hit hn).trans hw.counts.2.2.1
      rw [part_succ] at h1 h2
      rw [part_succ, part_succ, part_succ]
      exact (h.step n hn _ (hw.localChoice (vertex n)) _ _ h1 h2).trans
        (add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl)
  have ht := step 22 le_rfl
  by
    simp only [part_eq] at ht
    exact (h.finish _ _ hw.counts).trans ht

def active (W : Marking) (s w : Pairs) (i j : Label) := if j ∈ W i then w i j else s i j
def extra (s w : Pairs) (i : Label) (a : Finset Label) := ∑ j ∈ a, (w i j - s i j)

theorem oriented (W : Marking) (s w : Pairs) :
    ∑ i, extra s w i (W i) =
      ∑ i, ∑ j, (active W s w i j - s i j) :=
  sum_congr rfl fun i _ =>
    calc
      _ = ∑ j ∈ (univ.filter fun j => j ∈ W i), (w i j - s i j) :=
        sum_congr (by ext j; simp) (fun _ _ => rfl)
      _ = _ := by
        rw [sum_filter]
        exact sum_congr rfl fun j _ => by by_cases h : j ∈ W i <;> simp [active, h]

theorem cancel (hw : Valid q W) {s w : Pairs} (hs : ∀ i j, s i j = s j i)
    (hwk : ∀ i j, w i j = w j i) :
    ∑ i, extra s w i (W i) = 2*(pairs (active W s w) - pairs s) :=
  have symm (i j : Label) :
      active W s w i j - s i j = active W s w j i - s j i := by
    simp only [active, hw.symm i j, hs i j, hwk i j]
  have diag (i : Label) : active W s w i i - s i i = 0 :=
    have hi : i ∉ W i := fun h =>
      have hm := (mem_filter.mp ((hw.localChoice i).1 h)).2
      by simp [edge_diag] at hm
    by simp [active, hi]
  by rw [oriented W s w, split_sum _ symm, pairs_sub]; simp [diag]

theorem lower_bound (hw : Valid q W) {s w : Pairs} (hs : ∀ i j, s i j = s j i)
    (hwk : ∀ i j, w i j = w j i)
    (hc : Certificate q (extra s w) p lower) :
    pairs s + lower/2 ≤ pairs (active W s w) :=
  have he := (hc.bound hw).trans_eq (cancel hw hs hwk)
  by linarith only [he]

end T22.Rank.Star
