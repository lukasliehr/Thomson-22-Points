import T22.ForcePlainProgram
import T22.ForceBernOrderedBox

/-! Ordered chamber comparisons on the three sorted product ranges. -/
noncomputable section
namespace T22.ForcePlain
open ForceBern
open Two
open ForceCross (R det_swap det_rotate)

def Ordered (w : Witness) (i k : Index) (all : Bool) :=
  ∀ x y z, Allowed i x → Allowed i y → Allowed k z →
    (span i).coord x ≤ (span i).coord y →
    (all = true → (span i).coord y ≤ (span k).coord z) →
    0 ≤ det x y z → 0 ≤ plain w i i k x y z

variable {w : Witness} {i j k : Index} {all : Bool}

theorem plain_swap (hw : w ∈ witnesses) (i k : Index) (x y z : ℝ) :
    plain w i i k x y z = plain w i i k y x z := by
  simp only [plain,work_swap w hw i i x y z,work_swap w hw i k y z x,
    work_swap w hw k i z x y]
  ring

theorem plain_rotate (w : Witness) (i : Index) (x y z : ℝ) :
    plain w i i i x y z = plain w i i i y z x := by unfold plain; ring

theorem fromOrdered (hw : w ∈ witnesses) (ha : all = true → k = i)
    (h : Ordered w i k all) : Valid w i i k :=
  have hs {x y z : ℝ} (hx : Allowed i x) (hy : Allowed i y) (hz : Allowed k z)
      (hd : 0 ≤ det x y z) (he : (span i).coord x ≤ (span i).coord y) :
      0 ≤ plain w i i k x y z :=
    if hm : all = true then
      by
        have eq := ha hm
        subst k
        exact (le_total ((span i).coord y) ((span i).coord z)).elim
          (fun yz => h _ _ _ hx hy hz he (fun _ => yz) hd)
          (fun zy => (le_total ((span i).coord x) ((span i).coord z)).elim
            (fun xz => (h _ _ _ hx hz hy xz (fun _ => zy)
              (hd.trans_eq (show det x y z = det x z y by unfold det; ring))).trans_eq
              ((plain_rotate w i x z y).trans ((plain_swap hw i i z y x).trans
                (plain_rotate w i x y z).symm)))
            (fun zx => (h _ _ _ hz hx hy zx (fun _ => he)
              (hd.trans_eq (det_rotate _ _ _).symm)).trans_eq (plain_rotate w i z x y)))
    else h _ _ _ hx hy hz he (fun h => (hm h).elim) hd
  fun x y _ hx hy hz hd =>
    (le_total ((span i).coord x) ((span i).coord y)).elim (hs hx hy hz hd)
      fun he => (hs hy hx hz (hd.trans_eq (det_swap _ _ _)) he).trans_eq
        (plain_swap hw _ _ _ _ _)

variable {P : CAP.Bernstein.Params} {X Y d : ℕ}

theorem viaCode (hd : 0 < d) (hi : (triple w i j k).agreesR P X d = true)
    {u v t : ℝ} (hx : Allowed i u) (hy : Allowed j v) (hz : Allowed k t)
    (hp : 0 ≤ CAP.Bernstein.pEval P X ((span i).coord u)
      ((span j).coord v) ((span k).coord t)) :
    0 ≤ plain w i j k u v t :=
  have h₀ := (div_nonneg hp (Nat.cast_nonneg d)).trans_eq (R.agreesR_sound hd hi _ _ _).symm
  by simpa only [triple_eq,(Span.param (T22.ForcePlain.width _) hx).2,
    (Span.param (T22.ForcePlain.width _) hy).2,(Span.param (T22.ForcePlain.width _) hz).2] using h₀

theorem ordered (hd : 0 < d) (hi : (triple w i i k).agreesR P X d = true)
    (hs : OrderSign all P X Y)
    (hc : ConeOK P Y d (span i) (span i) (span k)) :
    Ordered w i k all :=
  fun _ _ _ hu hv ht h₁ h₂ hh =>
    viaCode hd hi hu hv ht (hs.on_box hc hu hv ht h₁ h₂ hh)

theorem fixed (hd : 0 < d) (hi : (triple w i j k).agreesR P X d = true)
    (hs : Sign P X Y)
    (hc : ConeOK P Y d (span i) (span j) (span k)) :
    Valid w i j k :=
  fun _ _ _ hu hv ht hh =>
    let ⟨hw,wa,wb,wc,he⟩ := hc
    let ⟨hx,ex⟩ := Span.param wa hu
    let ⟨hy,ey⟩ := Span.param wb hv
    let ⟨hz,ez⟩ := Span.param wc ht
    viaCode hd hi hu hv ht
      (hs _ _ _ hx hy hz (negDet_le hw he (by rw [ex,ey,ez]; exact hh)))

end T22.ForcePlain
