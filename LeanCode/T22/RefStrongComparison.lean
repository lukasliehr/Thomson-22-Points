import T22.RefStrongExpenses

noncomputable section
namespace T22.Labelled.Seal.Case
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open CAP.ThreePoint Unordered
open scoped RealInnerProductSpace
variable (g : Case)

def TriGood (Y : Config) (i j k : Label) : Prop :=
  g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k

theorem tri_bound {F : Poly} {a : Entry} {b : ℕ} (hm : Models triLayout a F)
    (h : triTest a b = true) {x : Vector3} (hx : Cube x) :
    ((b:ℝ) - 2^127)/10^30 ≤ eval x F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := Digits.bound hm triSound hc hx
  have h₂ : ((b:ℝ)-2^127)*a.den ≤
      10^30 * (Digits.score triLayout.W triLayout.slots a.num : ℝ) :=
    by exact_mod_cast of_decide_eq_true ht
  (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm.1 : (0:ℝ)<a.den)).mp
    (by linarith only [h₁,h₂])

theorem tri_sound (ok : validStore g.rows = true) {Y : Config} (ha : admissible Y)
    (hY : InBox (fun i j => (segment g.q i j).prod) Y)
    {i j k : Label} (h : Distinct3 i j k) (hp : g.pass i j k = true) : g.TriGood Y i j k :=
  let s := fun a b => (segment g.q a b).prod
  let x : Vector3 := ![(s i j).coord ⟪Y i,Y j⟫, (s i k).coord ⟪Y i,Y k⟫, (s j k).coord ⟪Y j,Y k⟫]
  have hX : Cube x := fun a => by
    fin_cases a
    · exact (s i j).cube (hY i j h.1)
    · exact (s i k).cube (hY i k h.2.1)
    · exact (s j k).cube (hY j k h.2.2)
  have hu : eval x ((s i j).affine 0) = ⟪Y i,Y j⟫ := (s i j).eval_affine rfl
  have hv : eval x ((s i k).affine 1) = ⟪Y i,Y k⟫ := (s i k).eval_affine rfl
  have hw : eval x ((s j k).affine 2) = ⟪Y j,Y k⟫ := (s j k).eval_affine rfl
  have ⟨_F,he,hn⟩ := g.triangle_eq ok h
  have h₁ := tri_bound he hp hX
  have h₂ := hn x hX (determinant_nonneg ha x i j k hu hv hw)
  ((h₁.trans_eq (map_sub (eval x) _ _)).trans (sub_le_self _ h₂)).trans_eq
    (g.forms.eval_triplePoly Y x i j k hu hv hw)

def Symmetric : Prop :=
  (∀ i j : Label, g.led.loss i.val j.val = g.led.loss j.val i.val) ∧
  (∀ i j k : Label, g.led.net i.val j.val k.val = g.led.net j.val i.val k.val ∧
    g.led.net i.val j.val k.val = g.led.net i.val k.val j.val)

instance : Decidable g.Symmetric := by unfold Symmetric; infer_instance

theorem swap_share (Y : Config) (i j k : Label) :
    g.forms.shares Y i j k = g.forms.shares Y j i k :=
  have e : g.share i j k = g.share j i k := by
    simp only [share,norm,segment,shareWord,tag_swap g.q i j,min_comm i j,max_comm i j,
      eq_comm (a := i) (b := j)]
  congrArg₂ (fun p : Uni => fun x => Polynomial.eval x p) e (real_inner_comm _ _)

theorem pair_flip (o : g.Symmetric) (Y : Config) (i j : Label) (h : g.PairGood Y i j) :
    g.PairGood Y j i :=
  have hd : diagonal (g.forms.roots Y) i j = diagonal (g.forms.roots Y) j i :=
    by unfold diagonal; ring
  have hs (k : Label) : (if i ≠ k ∧ j ≠ k then g.forms.shares Y i j k else 0) =
      (if j ≠ k ∧ i ≠ k then g.forms.shares Y j i k else 0) :=
    by simp only [and_comm,g.swap_share Y i j k]
  have he : extras Zero Y i j = extras Zero Y j i := by simp [extras,Zero]
  have eb : g.billed i j = g.billed j i := by simp only [billed,Ledger.rawLoss,o.1 i j]
  by simpa only [PairGood,K,allocated,hs,hd,zonal_swap g.forms Y i j,he,eb,
       norm_sub_rev (Y i) (Y j)] using h

theorem flip₁ (o : g.Symmetric) (Y : Config) (i j k : Label)
    (h : g.TriGood Y i j k) : g.TriGood Y j i k :=
  have e : tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) j i k :=
    by rw [tri,tri,g.swap_share Y i j k,root_swap g.forms Y k i j]; ring
  have z : g.credit i j k = g.credit j i k := by simp only [credit,Ledger.rawTriple,(o.2 i j k).1]
  z.symm.trans_le (le_trans h e.le)

theorem flip₂ (o : g.Symmetric) (Y : Config) (i j k : Label)
    (h : g.TriGood Y i j k) : g.TriGood Y i k j :=
  have e : tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) i k j :=
    by rw [tri,tri,g.swap_share Y j k i,root_swap g.forms Y i j k]; ring
  have z : g.credit i j k = g.credit i k j := by simp only [credit,Ledger.rawTriple,(o.2 i j k).2]
  z.symm.trans_le (le_trans h e.le)

theorem ordered (o : g.Symmetric) (Y : Config)
    (h : ∀ i j k, i < j → j < k → g.TriGood Y i j k)
    (i j k : Label) (hd : Distinct3 i j k) : g.TriGood Y i j k :=
  have step {a b c : Label} (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) : g.TriGood Y a b c :=
    (lt_or_gt_of_ne hbc).elim (h a b c hab) fun cb =>
      g.flip₂ o Y a c b ((lt_or_gt_of_ne hac).elim
        (fun ac => h a c b ac cb)
        (fun ca => g.flip₁ o Y c a b (h c a b ca hab)))
  (lt_or_gt_of_ne hd.1).elim
    (fun e => step e hd.2.1 hd.2.2)
    (fun e => g.flip₁ o Y j i k (step e hd.2.2 hd.2.1))

end T22.Labelled.Seal.Case
