import T22.FaceSolidChecks
import T22.FaceSolidTotals
import T22.RankSolidRows

/-! Summing the charged triples and the univariate bounds for the
exceptional solid row. The two remaining numerical inputs here concern
the triangle certificates and the total four-point correction. -/
noncomputable section
namespace T22.Labelled.Seal.Solid
open CAP.ThreePoint CAP.Wsos Finset
open Moment.QuadCharge

theorem Book.applies (a : Book) (g : Case)
    (ok : validStore g.rows = true) (hc : ∀ i, g.costs i = true)
    (balanced : a.balanced g = true) (symm : g.Symmetric)
    (pairs : ∀ i j : Label, i < j → a.checked g i j = true)
    {Y : Config} (hs : Census.State Y g.q) (hp : Price.Compatible Y g.q)
    (hf : Census.Full Y g.q) (hn : Packed.Bern.Nonedges Y g.q)
    (ha : Strong.Angles g.q Y) (tr : ascending g Y)
    (four : (∑ i, ∑ j, ∑ k, Q Y i j k) ≤ 20/10^6) :
    185.28753615 < energy Y := by
  have hi := inBox hs hp hf hn
  have cost {i j : Label} (h : i < j) := a.valid g ok hs.minimal.1 hi h.ne (pairs i j h)
  have all (i j : Label) (h : i ≠ j) : a.Value g Y i j :=
    (lt_or_gt_of_ne h).elim cost (fun e => a.flip g Y _ _ (cost e))
  have right := a.upper g (c := charged g Y) hs.minimal.1 (ordering g Y symm tr) all
  have left := a.surplus g ok hc balanced hs.minimal.1
  rw [charged_sum g Y hs ha] at right
  change Strong.total (Q Y) ≤ 20/10^6 at four
  linarith only [left,right,four]

theorem exclude {Y : Config}
    (hs : Census.State Y solid.q) (hp : Price.Compatible Y solid.q)
    (hf : Census.Full Y solid.q) (hn : Packed.Bern.Nonedges Y solid.q)
    (ha : Strong.Angles solid.q Y) (tr : ascending solid Y)
    (four : (∑ i, ∑ j, ∑ k, Q Y i j k) ≤ 20/10^6) :
    185.28753615 < energy Y :=
  ledger.applies solid solid_rows solid_costs solid_balanced solid_symmetric solid_pairs
    hs hp hf hn ha tr four

end T22.Labelled.Seal.Solid
#print axioms T22.Labelled.Seal.Solid.exclude
