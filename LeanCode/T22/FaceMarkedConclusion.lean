import T22.FaceMarkedSum
import T22.FaceMarkedSolved

/-! One proof for all marked witnesses. Only the numeric ledger,
ascending signed triangles, charged four-point terms and the actual
pair test depend on the selected input. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Piece
open Finset Unordered Moment.Marked Moment.MarkCharge Rank.TripleSum
open scoped RealInnerProductSpace

theorem sumQ (b : Bank) (w : ℕ) (Y : Config) :
    triples (Q b w Y) = ∑ i, ∑ j, ∑ k, Q b w Y i j k := by
  unfold triples
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split
  · rfl
  · rename_i h
    simp only [Q,if_neg h]

theorem conclude {Y : Config} (b : Book) (a : Job) (bank : Bank) (E : Extra) (n : ℕ)
    (s : Setup Y a.g.q a.g.word) (h : Endgame.Holds (Endgame.marking a.mesh Y) a.rule)
    (rows : validStore a.g.rows = true) (hc : ∀ i, costs a.g i = true)
    (ok : enough b a n) (rates : a.rates.valid a.g.q a.mesh a.rule)
    (pairs : ∀ i j : Label, i < j → b.Valid a Y i j)
    (hg : 0 ≤ Rank.pairs (Book.gate a Y))
    (ct : a.T = E.transfer)
    (htr : ∀ i j k : Label, i < j → j < k →
      a.g.credit i j k ≤ tri (a.g.forms.roots Y) (a.g.forms.shares Y) i j k +
        Q bank a.g.word Y i j k + E.amount a.g.q a.g.word Y i j k)
    (cor : (∑ i, ∑ j, ∑ k, Q bank a.g.word Y i j k) ≤ (n:ℝ)/2^52) :
    ceiling < energy Y := by
  have h₀ := enough_real b a n ok rows hc s.s.minimal.1
  have h₁ := a.rates.total s h rates
  have h₂ := kernel_price a.g s.s.minimal.1
  have h₃ := triples_mono htr
  rw [triples_add,triples_add,sumQ] at h₃
  have h₄ := E.extra_total s
  have h₅ : Rank.pairs (fun i j =>
      K (a.g.forms.roots Y) (a.g.forms.shares Y) (a.g.forms.zonal Y) (extras Zero Y) i j +
      Book.gate a Y i j + a.T.price a.g.word Y a.g.q i j +
      a.rates.fee a.mesh a.rule Y a.g.q i j + b.fee i j)
      ≤ Rank.pairs (fun i j => 2 * ‖Y i-Y j‖⁻¹) := Rank.pairs_mono pairs
  rw [Rank.pairs_add,Rank.pairs_add,Rank.pairs_add,Rank.pairs_add,Rank.pairs_scale,ct] at h₅
  unfold ceiling
  change _ ≤ 2 * energy Y at h₅
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,hg,cor]

theorem gate_total {Y : Config} (a : Job)
    (q : a.g.q = a.gates.q) (w : a.g.word = a.gates.word)
    (s : Setup Y a.g.q a.g.word)
    (hs : (0:ℤ) ≤ ∑ i, ∑ j, if i<j then
      a.gates.cost i j (Gates.mode Y a.gates.q i j) else 0) :
    0 ≤ Rank.pairs (Book.gate a Y) := by
  unfold Book.gate
  rw [q,w] at s ⊢
  exact a.gates.total s hs (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end T22.Labelled.Seal.Marked.Piece
