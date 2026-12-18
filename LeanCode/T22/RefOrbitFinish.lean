import T22.RefOrbitMerge

/-! Only the compressed Gram constants and the finite ledger remain
after the receipt checks. The ledger uses a common 48-bit scale. -/
noncomputable section
namespace T22.WeakOrbit
open Labelled Labelled.Kronecker Entry Finset MvPolynomial
open Labelled.Seal (pairLayout pairSound)

def caps (rc zc : List ℕ) (i : L) : ℤ := ↑(rc.getD i.val 0) + ↑(zc.getD i.val 0)

def base (rc zc : List ℕ) : ℤ := ((List.finRange 22).map (caps rc zc)).sum

theorem scheduled_eq (v : List ℤ) : scheduled v = wage v.sum := by
  induction v with
  | nil => simp [scheduled,wage]
  | cons a l ih =>
    change (wage a + scheduled l) = _
    rw [ih,List.sum_cons]
    simp [wage,add_div]

variable {g : Chart} {k : Fin 4} {rc zc : List ℕ} {Y : Config}
theorem line_bound (h : admissible Y) (hs : validStore g.rows = true)
    (i : L) (hi : overhead g rc zc i = true) :
    g.forms.roots Y i i i + g.forms.zonal Y i i ≤ wage (caps rc zc i) := by
  obtain ⟨hr,hz⟩ := Bool.and_eq_true_iff.mp hi
  have h₀ := g.at_root i
  have hx : Cube 0 := fun _ => by simp
  have cv := Data.eval_one h (0 : Vector3) i
  have ar : At pairLayout 0 (g.mixed i i i (integer 1) (integer 1) (integer 1)
      (integer 0) (integer 0)) (g.forms.roots Y i i i) :=
    ⟨_,g.mixed_eq hs Models.one Models.one Models.one h₀ h₀,
      g.forms.eval_rootPoly _ _ _ _ _ cv cv cv⟩
  have az : At pairLayout 0 (g.zonal i i (integer 1)) (g.forms.zonal Y i i) :=
    ⟨_,g.zonal_eq hs i i Models.one,g.forms.eval_zonalPoly _ _ _ _ cv⟩
  have h₁ := price_bound pairSound hx ar.neg hr
  have h₂ := price_bound pairSound hx az.neg hz
  simp only [wage,caps,Int.cast_add,Int.cast_neg] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem base_bound (h : Live k Y) (hs : validStore g.rows = true)
    (hc : ∀ i, overhead g rc zc i = true) :
    mean Y (overheadReal g) ≤ wage (base rc zc) := by
  rw [← mean_const Y (wage _)]
  apply mean_mono
  intro j
  have e := sum_le_sum (s := (univ : Finset L)) fun i _ =>
    line_bound (h.shift j).s.minimal.1 hs i (hc i)
  rw [sum_add_distrib] at e
  have v : ∑ i, wage (caps rc zc i) = wage (base rc zc) := by
    rw [base,←scheduled_eq,scheduled,List.map_map,
      ←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    rfl
  exact e.trans_eq v

def enough (k : Fin 4) (rc zc : List ℕ) (bonus : ℤ) (s : Rates)
    (b : List Group) (l : List Local) :=
  cover b l && conform s l && Nat.ble (size k) (credit k b) && decide (0 ≤ bonus) &&
  decide (18528753615 * 2^48 < 100000000 *
    ((b.map Group.due).sum + (l.map Local.due).sum + bonus - base rc zc))

def Conclusion (k : Fin 4) := ∀ Y, Moment.Marked.Context Y Census.refCode →
  Price.Stages.First k Y → ceiling < energy Y

theorem finish {l : List Local} {b : List Group} {bonus : ℤ} {s : Rates} {fees : List Bill}
    (hs : validStore g.rows = true) (hw : g.word = word k)
    (hc : ∀ i, overhead g rc zc i = true)
    (hp : b.all (fun r => r.accept g k bonus fees) = true)
    (ht : l.all (fun r => r.accept g k) = true)
    (hf : chargeList l = fees)
    (he : enough k rc zc bonus s b l = true) : Conclusion k := by
  intro Y a d
  obtain ⟨e,hf'⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨e,hz⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨e,hn⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨hco,hr⟩ := Bool.and_eq_true_iff.mp e
  have h := live a d
  rw [←hf] at hp
  have hb := bank h hs hw (covered hco) (List.all_eq_true.mp hp) (List.all_eq_true.mp ht)
    hr (Nat.ble_eq.mp hn) (of_decide_eq_true hz)
  have hu := base_bound h hs hc
  have hl : (18528753615:ℝ)*2^48 < 100000000 *
      (((b.map Group.due).sum:ℝ) + ((l.map Local.due).sum:ℝ) + (bonus:ℝ) - (base rc zc:ℝ)) :=
    by exact_mod_cast of_decide_eq_true hf'
  rw [scheduled_eq,scheduled_eq] at hb
  unfold wage at hb hu
  unfold ceiling
  linarith only [hb,hu,hl]

end T22.WeakOrbit
