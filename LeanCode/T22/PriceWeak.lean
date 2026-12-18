import T22.PriceOrbit
import T22.PriceRelabel

/-! Composition of the nonempty insertion branch after the 16,060-row file.
The input to a later stage is the very same graph, with the same order,
coordinates, contacts and inserted diagonals. -/
noncomputable section
namespace T22.Price
open Rank.Labels

def ChartPass (a b : ℕ) : Prop :=
  ∀ i < Census.weak.size, a.testBit i = true → b.testBit i = false →
    Chart.Cell.Closed (Census.weak.row i) Chart.Cell.start

open Stages in
structure WeakCertificates : Prop where
  calibrated : ∀ i < Census.weak.size, after_global.testBit i = false →
    ∃ s, Calibrated (Census.weak.row i) s
  charts : ChartPass after_global after_charts
  cuts : ChartPass after_charts after_cuts
  deep : ChartPass after_cuts after_deep
  slices : ChartPass after_deep after_slices
  moments : ∀ i r, (i,r) ∈ remaining → Sums.Checked r (Census.weak.row i) (fun _ => True)
  orbits : ∀ k, Sums.Checked (reference k) Census.refCode (First k)

variable {Y : Config} {i : ℕ} {a b : ℕ}

theorem next (h : ChartPass a b)
    (hy : Census.State Y (Census.weak.row i)) (hb : Compatible Y (Census.weak.row i))
    (hf : Fan Y (Census.weak.row i)) (hn : ¬ Census.Full Y (Census.weak.row i))
    (hi : i < Census.weak.size) (ha : a.testBit i = true) : b.testBit i = true :=
  Bool.eq_true_of_not_eq_false fun e =>
    (Chart.Cell.exclude hy hb hf hn (h i hi ha e)).not_ge hy.bound

open Stages in
theorem remaining_bound (h : WeakCertificates)
    (hy : Census.State Y (Census.weak.row i)) (hb : Compatible Y (Census.weak.row i))
    (hf : Fan Y (Census.weak.row i)) (hn : ¬ Census.Full Y (Census.weak.row i))
    (hi : i < Census.weak.size) (hd : ∀ r, Census.weak.row i ≠ Census.weak.row (Census.index r)) :
    ceiling < energy Y :=
  have hg : after_global.testBit i = true := Bool.eq_true_of_not_eq_false fun e =>
    let ⟨_,hs⟩ := h.calibrated i hi e
    (calibrated_excludes hs hy hb hn).not_ge hy.bound
  have ha := next h.charts hy hb hf hn hi hg
  have hc := next h.cuts hy hb hf hn hi ha
  have he := next h.deep hy hb hf hn hi hc
  have hs := next h.slices hy hb hf hn hi he
  (Stages.cases hi hs hd).elim
    (fun e =>
      have eq := (congrArg Census.weak.row e).trans ref_label
      have n : ¬Census.Full Y Census.refCode := eq ▸ hn
      let ⟨k,hk⟩ := first_orbit n
      Sums.checked_excludes (valid_ref k) (h.orbits k) (eq ▸ hy) (eq ▸ hb) (eq ▸ hf) n hk)
    (fun ⟨r,hr⟩ => Sums.checked_excludes (budget_ok hr) (h.moments i r hr) hy hb hf hn trivial)

theorem weak (h : WeakCertificates) (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r)) : ceiling < energy Y :=
  let ⟨_,hi,e⟩ := hm
  remaining_bound h (e.symm ▸ hy) (e.symm ▸ hb) (e.symm ▸ hf) (e.symm ▸ hn) hi (e.symm ▸ hd)

end T22.Price
