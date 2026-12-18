import T22.RefStrongComparison

noncomputable section
namespace T22.Labelled.Seal
open CAP.ThreePoint
namespace Case

structure Verified (g : Case) (r : Route) : Prop where
  rows : validStore g.rows = true
  total : g.Total
  costs : ∀ i, g.costs i = true
  symmetric : g.Symmetric
  orders : g.orders ≤ 5
  degree : g.degree ≤ 4
  pairs : ∀ i j, i < j → g.pairPass i j = true
  route : ∀ i j k, i < j → j < k → r.Valid g i j k
  covered : r.Run g 0 r.count

theorem restore {g : Case} {r : Route} (ok : Verified g r)
    {Y : Config} (ha : admissible Y) (hi : InBox (fun i j => (segment g.q i j).prod) Y)
    (i j k : Label) (a : i < j) (b : j < k) : g.TriGood Y i j k :=
  let t := fun n => Fold.order i j k n
  have hd : Distinct3 i j k := ⟨a.ne,(a.trans b).ne,b.ne⟩
  let f := g.flip₁ ok.symmetric Y
  let h := g.flip₂ ok.symmetric Y
  have anyOrder : ∀ n, (Distinct3 (t n).1 (t n).2.1 (t n).2.2 →
      g.pass (t n).1 (t n).2.1 (t n).2.2 = true) → g.TriGood Y i j k :=
    let use {x y z} (e : Distinct3 x y z) (v : Distinct3 x y z → g.pass x y z = true) :=
      g.tri_sound ok.rows ha hi e (v e)
    fun n => match n with
    | 0 => use hd
    | 1 => fun e => h i k j (use ⟨hd.2.1,hd.1,hd.2.2.symm⟩ e)
    | 2 => fun e => f j i k (use ⟨hd.1.symm,hd.2.2,hd.2.1⟩ e)
    | 3 => fun e => f j i k (h j k i (use ⟨hd.2.2,hd.1.symm,hd.2.1.symm⟩ e))
    | 4 => fun e => h i k j (f k i j (use ⟨hd.2.1.symm,hd.2.2.symm,hd.1⟩ e))
    | _+5 => fun e => f j i k (h j k i (f k j i (use ⟨hd.2.2.symm,hd.2.1.symm,hd.1.symm⟩ e)))
  anyOrder (r.index i j k % 8) (r.reuse ok.orders ok.degree (ok.route i j k a b) ok.covered)

theorem exclude {g : Case} {r : Route} (ok : Verified g r)
    {Y : Config} (hs : Census.State Y g.q) (hp : Price.Compatible Y g.q)
    (hf : Census.Full Y g.q) (hn : Packed.Bern.Nonedges Y g.q) :
    185.28753615 < energy Y :=
  have hi := inBox hs hp hf hn
  have ha := hs.minimal.1
  have h {i j : Label} (e : i < j) := g.pair_sound ok.rows ha hi e.ne (ok.pairs i j e)
  have h' := compare (Y := Y) (share := g.forms.shares Y) (extra := extras Zero Y)
    (g.forms.roots_nonneg ha) (g.forms.zonal_nonneg ha)
    (g.ordered ok.symmetric Y (restore ok ha hi))
    (fun i j e => (lt_or_gt_of_ne e).elim h fun u => g.pair_flip ok.symmetric Y j i (h u))
  (g.total_bound ok.rows ok.costs ok.total ha).trans_le (by simpa [off,extras,Zero] using h')

end Case
end T22.Labelled.Seal
