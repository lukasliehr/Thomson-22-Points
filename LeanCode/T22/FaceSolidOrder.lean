import T22.FaceSolidLedger
import T22.MomentAdjust
import T22.MomentSigns

/-! The four-label transfer is indexed only by increasing triples.
Distribute it over the six orders used in the angular sum. -/
noncomputable section
namespace T22.Labelled.Seal.Solid
open CAP.ThreePoint CAP.Wsos Finset Unordered
open Moment.QuadCharge Moment.Solid

def spread (f : Triple) (i j k : Label) : ℝ :=
  f i j k + f j k i + f k i j + f j i k + f k j i + f i k j

theorem spread_sum (f : Triple) : Strong.total (spread f) = 6 * Strong.total f := by
  let flip : Triple := fun i j k => f j i k
  have r : Strong.total flip = Strong.total f := sum_comm
  have h₀ := Strong.cyclic f
  have h₁ := Strong.cyclic (fun i j k => f j k i)
  have h₂ := Strong.cyclic flip
  have h₃ := Strong.cyclic (fun i j k => flip j k i)
  simp only [Strong.total,flip] at r h₀ h₁ h₂ h₃
  simp only [Strong.total,spread,sum_add_distrib]
  linarith only [r,h₀,h₁,h₂,h₃]

theorem spread_one (Y : Config) {i j k : Label} (ij : i < j) (jk : j < k) :
    spread (Q Y) i j k = Q Y i j k := by
  simp only [spread,Q,not_lt.mpr ij.le,not_lt.mpr jk.le,
    not_lt.mpr (ij.trans jk).le,false_and,and_false,if_false,add_zero]

theorem spread_dsum (Y : Config) : dsum3 (spread (Q Y)) = 6 * Strong.total (Q Y) := by
  have eq (i j k : Label) : (if Distinct3 i j k then spread (Q Y) i j k else 0) =
      spread (Q Y) i j k := by
    by_cases h : Distinct3 i j k
    · rw [if_pos h]
    rw [if_neg h]
    have z (a b c : Label) (p : ¬Distinct3 a b c) : Q Y a b c = 0 :=
      if_neg (fun e => p ⟨e.1.ne,(e.1.trans e.2).ne,e.2.ne⟩)
    unfold spread
    rw [z i j k h,z j k i (by unfold Distinct3 at *;grind),
      z k i j (by unfold Distinct3 at *;grind),z j i k (by unfold Distinct3 at *;grind),
      z k j i (by unfold Distinct3 at *;grind),z i k j (by unfold Distinct3 at *;grind)]
    simp
  simp only [dsum3,sum3,eq]
  exact spread_sum _

variable (g : Case) (Y : Config)

def charged (i j k : Label) : ℝ :=
  g.adjusted Y signs i j k - spread (Q Y) i j k

theorem charged_sum (hs : Census.State Y g.q) (ha : Strong.Angles g.q Y) :
    dsum3 (charged g Y) = dsum3 g.credit - 6 * Strong.total (Q Y) :=
  have e : dsum3 (charged g Y) = dsum3 (g.adjusted Y signs) - dsum3 (spread (Q Y)) :=
    by simp only [dsum3,sum3,charged,← sum_sub_distrib,ite_sub_ite,sub_zero]
  e.trans (by rw [g.same_lower hs ha,spread_dsum])

def ascending := ∀ i j k : Label, i < j → j < k →
  g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
    bonus g.q Y signs i j k + Q Y i j k

def Bill (i j k : Label) := charged g Y i j k ≤
  tri (g.forms.roots Y) (g.forms.shares Y) i j k

theorem reorder₁ (o : g.Symmetric) (i j k : Label) (h : Bill g Y i j k) : Bill g Y j i k :=
  have e : tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) j i k :=
    by rw [tri,tri,g.swap_share Y i j k,root_swap g.forms Y k i j];ring
  have z : charged g Y i j k = charged g Y j i k := by
    simp only [charged,Case.adjusted,Case.credit,Ledger.rawTriple,(o.2 i j k).1,bonus_first g.q Y signs i j k,spread]
    ring
  z.symm.trans_le (le_trans h e.le)

theorem reorder₂ (o : g.Symmetric) (i j k : Label) (h : Bill g Y i j k) : Bill g Y i k j :=
  have e : tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) i k j :=
    by rw [tri,tri,g.swap_share Y j k i,root_swap g.forms Y i j k];ring
  have z : charged g Y i j k = charged g Y i k j := by
    simp only [charged,Case.adjusted,Case.credit,Ledger.rawTriple,(o.2 i j k).2,bonus_last g.q Y signs i j k,spread]
    ring
  z.symm.trans_le (le_trans h e.le)

theorem ordering (o : g.Symmetric) (e : ascending g Y)
    (i j k : Label) (hd : Distinct3 i j k) : Bill g Y i j k :=
  have h (a b c : Label) (ab : a < b) (bc : b < c) : Bill g Y a b c :=
    by unfold Bill charged Case.adjusted;rw [spread_one Y ab bc];linarith only [e a b c ab bc]
  have step {a b c : Label} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) : Bill g Y a b c :=
    (lt_or_gt_of_ne hbc).elim (h a b c hab) fun cb =>
      reorder₂ g Y o a c b ((lt_or_gt_of_ne hac).elim
        (fun ac => h a c b ac cb)
        (fun ca => reorder₁ g Y o c a b (h c a b ca hab)))
  (lt_or_gt_of_ne hd.1).elim
    (fun e => step e hd.2.1 hd.2.2)
    (fun e => reorder₁ g Y o j i k (step e hd.2.2 hd.2.1))

end T22.Labelled.Seal.Solid
