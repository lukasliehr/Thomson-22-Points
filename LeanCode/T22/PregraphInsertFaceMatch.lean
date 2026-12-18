import T22.PregraphWeakLift
import T22.PregraphInsertJoin
import T22.PregraphInsertAngles

/-! Bind each sign to the checked common angular word by the exact
affine transformation. The ordering shortcut is used only when the
corresponding subintervals are identical. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open CAP CAP.Bernstein ForceBern
open ForceCross (R det_swap det_rotate)
open ForcePlain.Move (source accepts)
open Two.Program (grid move)

def FaceMatch (adj : ℝ → ℝ → ℝ → ℝ) (i j k : J) (P : Params) (X d : ℕ) :=
  ∀ x y z, In i x → In j y → In k z →
    (localCost i j k x y z + adj x y z) - Raw.angular (key i) (key k) x y z =
      pEval P X ((span i).coord x) ((span j).coord y) ((span k).coord z) / (d : ℝ)

variable {i j k : J} {P : Params} {X Y Z A B C h l xD yD zD d : ℕ}

variable {adj : ℝ → ℝ → ℝ → ℝ} {r : R}

theorem faceMatch_of
    (hrCode : ∀ a b c, r.val a b c =
      adj (arg (span i) a) (arg (span j) b) (arg (span k) c))
    (h1 : 0 < A) (h2 : 0 < xD) (h3 : 0 < yD) (h4 : 0 < zD)
    (e : A*xD = B*yD) (g : C*1000^(3*P.n)*zD = B*yD)
    (hA : ∀ x y z, Raw.angular (key i) (key k) x y z = pEval (source P l) Z x y z / (zD:ℝ))
    (hB : (Code.localR i j k + r).agreesR (source P h) Y yD = true)
    (hC : accepts P (source P h) (grid P l (span i) (span j) (span k)) X Y Z A B C = true) :
    FaceMatch adj i j k P X xD := by
  intro a b c ha hb hc
  let x := (span i).coord a
  let y := (span j).coord b
  let z := (span k).coord c
  have ex := (Span.param (width i) ha).2
  have ey := (Span.param (width j) hb).2
  have ez := (Span.param (width k) hc).2
  have hτ : (zD:ℝ)*Raw.angular (key i) (key k) a b c = pEval (source P l) Z a b c := by
    rw [hA,mul_div_cancel₀ _ (by positivity : (zD:ℝ) ≠ 0)]
  have hρ : (yD:ℝ)*(localCost i j k a b c + adj a b c) = pEval (source P h) Y x y z := by
    have hh := R.agreesR_sound h3 hB x y z
    simp only [R.val_add,hrCode,Code.localR_eq,x,y,z,ex,ey,ez] at hh
    rw [hh,mul_div_cancel₀ _ (by positivity : (yD:ℝ) ≠ 0)]
  have hE : (A:ℝ)*xD = (B:ℝ)*yD := by exact_mod_cast e
  have hG : (C:ℝ)*1000^(3*P.n)*zD = (B:ℝ)*yD := by exact_mod_cast g
  have hm := move hC (width i) (width j) (width k) x y z
  simp only [x,y,z,ex,ey,ez] at hm
  rw [← hτ,← hρ] at hm
  rw [eq_div_iff (by positivity : (xD:ℝ) ≠ 0)]
  refine mul_left_cancel₀ (by positivity : (A:ℝ) ≠ 0) ?_
  linear_combination -(hm) + ((localCost i j k a b c + adj a b c) - Raw.angular (key i) (key k) a b c) * hE +
    Raw.angular (key i) (key k) a b c*hG


theorem fee_full (he : key i = key j) (hv : FaceMatch adj i j k P X d)
    (hs : Sign P X Y) (hc : ConeOK P Y d (span i) (span j) (span k))
    {x y z : ℝ} (hx : In i x) (hy : In j y) (hz : In k z)
    (hd : 0 ≤ det x y z) :
    0 ≤ rowInsert.slack (side i x) (side j y) (side k z) + adj x y z := by
  obtain ⟨hw,wa,wb,wc,eq⟩ := hc
  obtain ⟨rx,ex⟩ := Span.param wa hx
  obtain ⟨ry,ey⟩ := Span.param wb hy
  obtain ⟨rz,ez⟩ := Span.param wc hz
  have hp := hs _ _ _ rx ry rz (negDet_le hw eq (by rw [ex,ey,ez];exact hd))
  have hn := (div_nonneg hp (Nat.cast_nonneg _)).trans_eq (hv x y z hx hy hz).symm
  exact hn.trans (by linarith only [bridge he hx hy hz hd])

theorem forOrdinary (hv : FaceMatch strongAdj 6 6 6 P X d)
    (hs : Sign P X Y) (hc : ConeOK P Y d (span 6) (span 6) (span 6)) :
    ∀ x y z, x ∈ Price.Chart.box false false → y ∈ Price.Chart.box false false →
      z ∈ Price.Chart.box false false → 0 ≤ det x y z →
      0 ≤ rowInsert.comp ⟨true,x⟩ ⟨true,y⟩ ⟨true,z⟩ := by
  intro x y z hx hy hz hd
  have H {t : ℝ} (ht : t ∈ Price.Chart.box false false) : In 6 t := by
    change (⟨475,795⟩ : Span).contains t
    change t ∈ Set.Icc (0.475:ℝ) 0.795 at ht
    norm_num [Span.contains] at ht ⊢
    constructor <;> linarith only [ht.1,ht.2]
  exact (fee_full rfl hv hs hc (H hx) (H hy) (H hz) hd).trans
    (add_le_add (le_refl _) (strong_le x y z hx hy hz))

theorem forInserted (hv : FaceMatch rimAdj 8 7 7 P X d)
    (hs : Sign P X Y) (hc : ConeOK P Y d (span 8) (span 7) (span 7)) :
    ∀ x y z, x ∈ Price.Chart.box true false → y ∈ Price.Chart.box false true →
      z ∈ Price.Chart.box false true → x < 0.475 → 0 ≤ det x y z →
      scale levyInsert ≤ rowInsert.comp ⟨true,x⟩ ⟨true,y⟩ ⟨true,z⟩ := by
  intro x y z hx hy hz weak hd
  have X8 : In 8 x := by
    change (⟨334,475⟩ : Span).contains x
    change x ∈ Set.Icc (0.334978:ℝ) 0.475 at hx
    norm_num [Span.contains] at hx ⊢
    constructor <;> linarith only [hx.1,hx.2]
  have H {t : ℝ} (ht : t ∈ Price.Chart.box false true) : In 7 t := by
    change (⟨515,795⟩ : Span).contains t
    change t ∈ Set.Icc (0.515:ℝ) 0.795 at ht
    norm_num [Span.contains] at ht ⊢
    constructor <;> linarith only [ht.1,ht.2]
  have hh := fee_full (by decide) hv hs hc X8 (H hy) (H hz) hd
  change 0 ≤ rowInsert.slack ⟨true,x⟩ ⟨true,y⟩ ⟨true,z⟩ + rimAdj x y z at hh
  unfold Data.comp
  linarith only [hh,rim_le x y z hx hy hz weak]

end T22.Pregraph.Insert.Fit
