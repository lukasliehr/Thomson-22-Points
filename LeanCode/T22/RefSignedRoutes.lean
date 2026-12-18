import T22.RefStrongApply
import T22.LocalAngleAccurate

noncomputable section
namespace T22.Labelled.Seal.Case
open CAP.ThreePoint

theorem recovered {g : Case} {r : Route} (ord : g.orders ≤ 5) (dg : g.degree ≤ 4) (rows : validStore g.rows = true) (sym : g.Symmetric) (covered : r.Run g 0 r.count)
    {Y : Config} (ha : admissible Y) (hi : InBox (fun i j => (segment g.q i j).prod) Y)
    (i j k : Label) (a : i < j) (b : j < k) (route : r.Valid g i j k) : g.TriGood Y i j k :=
  let t := fun n => Fold.order i j k n
  have hd : Distinct3 i j k := ⟨a.ne,(a.trans b).ne,b.ne⟩
  let f := g.flip₁ sym Y
  let h := g.flip₂ sym Y
  have anyOrder : ∀ n, (Distinct3 (t n).1 (t n).2.1 (t n).2.2 →
      g.pass (t n).1 (t n).2.1 (t n).2.2 = true) → g.TriGood Y i j k :=
    let use {x y z} (e : Distinct3 x y z) (v : Distinct3 x y z → g.pass x y z = true) :=
      g.tri_sound rows ha hi e (v e)
    fun n => match n with
    | 0 => use hd
    | 1 => fun e => h i k j (use ⟨hd.2.1,hd.1,hd.2.2.symm⟩ e)
    | 2 => fun e => f j i k (use ⟨hd.1.symm,hd.2.2,hd.2.1⟩ e)
    | 3 => fun e => f j i k (h j k i (use ⟨hd.2.2,hd.1.symm,hd.2.1.symm⟩ e))
    | 4 => fun e => h i k j (f k i j (use ⟨hd.2.1.symm,hd.2.2.symm,hd.1⟩ e))
    | _+5 => fun e => f j i k (h j k i (f k j i (use ⟨hd.2.2.symm,hd.2.1.symm,hd.1.symm⟩ e)))
  anyOrder (r.index i j k % 8) (r.reuse ord dg route covered)


variable (g : Case) (p : Patches)
def useTrip (r : Route) (i j k : Label) : Prop :=
  if Strong.face g.q i j k then g.facePass p i j k = true else r.Valid g i j k

instance (r : Route) (i j k : Label) : Decidable (g.useTrip p r i j k) :=
  by unfold useTrip; infer_instance

structure CheckedRoutes (r : Route) : Prop where
  rows : validStore g.rows = true
  total : g.Total
  costs : ∀ i, g.costs i = true
  symmetric : g.Symmetric
  pairs : ∀ i j, i < j → g.finePair i j = true
  supports : SoundPatches p
  orders : g.orders ≤ 5
  degree : g.degree ≤ 4
  covered : r.Run g 0 r.count
  routes : ∀ i j k, i < j → j < k → g.useTrip p r i j k

theorem exclude_routes {r : Route} (ok : g.CheckedRoutes p r) {Y : Config}
    (hs : Census.State Y g.q) (hp : Price.Compatible Y g.q)
    (hf : Census.Full Y g.q) (hn : Packed.Bern.Nonedges Y g.q)
    (ha : Strong.Angles g.q Y) : 185.28753615 < energy Y :=
  have hi := inBox hs hp hf hn
  have h {i j : Label} (e : i < j) := g.fine_sound ok.rows hs.minimal.1 hi e.ne (ok.pairs i j e)
  have tr (i j k : Label) (hij : i < j) (hjk : j < k) : g.Bound Y p i j k :=
    have d : Distinct3 i j k := ⟨hij.ne,(hij.trans hjk).ne,hjk.ne⟩
    have u := ok.routes i j k hij hjk
    if f : Strong.face g.q i j k = true then
      g.face_sound p ok.rows ok.supports hs hf hi d f (by simpa only [useTrip,if_pos f] using u)
    else
      g.common Y p (Bool.eq_false_iff.mpr f)
        (recovered ok.orders ok.degree ok.rows ok.symmetric ok.covered hs.minimal.1 hi i j k hij hjk (by simpa only [useTrip,if_neg f] using u))
  have h' := compare (Y := Y) (share := g.forms.shares Y) (extra := extras Zero Y)
    (g.forms.roots_nonneg hs.minimal.1) (g.forms.zonal_nonneg hs.minimal.1)
    (g.all_ordered p ok.symmetric Y tr)
    (fun i j e => (lt_or_gt_of_ne e).elim h fun u => g.pair_flip ok.symmetric Y j i (h u))
  (g.total_bound ok.rows ok.costs ok.total hs.minimal.1).trans_le
    (by simpa only [lower,g.same_lower hs ha p,show off (extras Zero Y) = 0 by simp [off,extras,Zero],
      zero_div,add_zero] using h')


end T22.Labelled.Seal.Case
