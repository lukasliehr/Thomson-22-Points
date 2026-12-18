import T22.RefStrongAngular
import T22.RefStrongSound

noncomputable section
namespace T22.Labelled.Seal.Case
open CAP.ThreePoint Unordered
variable (g : Case) (p : Patches)

theorem shifted₁ (o : g.Symmetric) (Y : Config) (i j k : Label)
    (h : g.Bound Y p i j k) : g.Bound Y p j i k :=
  have e : tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) j i k :=
    by rw [tri,tri,g.swap_share Y i j k,root_swap g.forms Y k i j]; ring
  have z : g.adjusted Y p i j k = g.adjusted Y p j i k := by simp only [adjusted,credit,Ledger.rawTriple,(o.2 i j k).1,bonus_first g.q Y p i j k]
  z.symm.trans_le (le_trans h e.le)

theorem shifted₂ (o : g.Symmetric) (Y : Config) (i j k : Label)
    (h : g.Bound Y p i j k) : g.Bound Y p i k j :=
  have e : tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) i k j :=
    by rw [tri,tri,g.swap_share Y j k i,root_swap g.forms Y i j k]; ring
  have z : g.adjusted Y p i j k = g.adjusted Y p i k j := by simp only [adjusted,credit,Ledger.rawTriple,(o.2 i j k).2,bonus_last g.q Y p i j k]
  z.symm.trans_le (le_trans h e.le)

theorem all_ordered (o : g.Symmetric) (Y : Config)
    (h : ∀ i j k, i < j → j < k → g.Bound Y p i j k)
    (i j k : Label) (hd : Distinct3 i j k) : g.Bound Y p i j k :=
  have step {a b c : Label} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) : g.Bound Y p a b c :=
    (lt_or_gt_of_ne hbc).elim (h a b c hab) fun cb =>
      g.shifted₂ p o Y a c b ((lt_or_gt_of_ne hac).elim
        (fun ac => h a c b ac cb)
        (fun ca => g.shifted₁ p o Y c a b (h c a b ca hab)))
  (lt_or_gt_of_ne hd.1).elim
    (fun e => step e hd.2.1 hd.2.2)
    (fun e => g.shifted₁ p o Y j i k (step e hd.2.2 hd.2.1))


def angularPass (i j k : Label) : Bool :=
  if Strong.face g.q i j k then g.facePass p i j k else g.pass i j k

structure SignedChecks : Prop where
  rows : validStore g.rows = true
  total : g.Total
  costs : ∀ i, g.costs i = true
  symmetric : g.Symmetric
  pairs : ∀ i j, i < j → g.finePair i j = true
  supports : SoundPatches p
  triples : ∀ i j k, i < j → j < k → g.angularPass p i j k = true

theorem exclude_signed (ok : g.SignedChecks p) {Y : Config}
    (hs : Census.State Y g.q) (hp : Price.Compatible Y g.q)
    (hf : Census.Full Y g.q) (hn : Packed.Bern.Nonedges Y g.q)
    (ha : Strong.Angles g.q Y) : 185.28753615 < energy Y :=
  have hi := inBox hs hp hf hn
  have h {i j : Label} (e : i < j) := g.fine_sound ok.rows hs.minimal.1 hi e.ne (ok.pairs i j e)
  have tr (i j k : Label) (hij : i < j) (hjk : j < k) : g.Bound Y p i j k :=
    have d : Distinct3 i j k := ⟨hij.ne,(hij.trans hjk).ne,hjk.ne⟩
    have u := ok.triples i j k hij hjk
    if f : Strong.face g.q i j k = true then
      g.face_sound p ok.rows ok.supports hs hf hi d f (by simpa only [angularPass,if_pos f] using u)
    else
      g.common Y p (Bool.eq_false_iff.mpr f)
        (g.tri_sound ok.rows hs.minimal.1 hi d (by simpa only [angularPass,if_neg f] using u))
  have h' := compare (Y := Y) (share := g.forms.shares Y) (extra := extras Zero Y)
    (g.forms.roots_nonneg hs.minimal.1) (g.forms.zonal_nonneg hs.minimal.1)
    (g.all_ordered p ok.symmetric Y tr)
    (fun i j e => (lt_or_gt_of_ne e).elim h fun u => g.pair_flip ok.symmetric Y j i (h u))
  (g.total_bound ok.rows ok.costs ok.total hs.minimal.1).trans_le
    (by simpa only [lower,g.same_lower hs ha p,show off (extras Zero Y) = 0 by simp [off,extras,Zero],
      zero_div,add_zero] using h')

end T22.Labelled.Seal.Case
