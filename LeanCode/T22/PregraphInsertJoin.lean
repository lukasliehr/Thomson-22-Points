import T22.PregraphInsertProgram

/-! Bind each sign to the checked common angular word by the exact
affine transformation. The ordering shortcut is used only when the
corresponding subintervals are identical. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open CAP CAP.Bernstein ForceBern
open ForceCross (R det_swap det_rotate)
open ForcePlain.Move (source accepts)
open Two.Program (grid move)

def LocalMatch (i j k : J) (P : Params) (X d : ℕ) :=
  ∀ x y z, In i x → In j y → In k z →
    localCost i j k x y z - Raw.angular (key i) (key k) x y z =
      pEval P X ((span i).coord x) ((span j).coord y) ((span k).coord z) / (d : ℝ)

variable {i j k : J} {P : Params} {X Y Z A B C h l xD yD zD d : ℕ}

theorem match_of
    (h1 : 0 < A) (h2 : 0 < xD) (h3 : 0 < yD) (h4 : 0 < zD)
    (e : A*xD = B*yD) (g : C*1000^(3*P.n)*zD = B*yD)
    (hA : ∀ x y z, Raw.angular (key i) (key k) x y z = pEval (source P l) Z x y z / (zD:ℝ))
    (hB : (Code.localR i j k).agreesR (source P h) Y yD = true)
    (hC : accepts P (source P h) (grid P l (span i) (span j) (span k)) X Y Z A B C = true) :
    LocalMatch i j k P X xD := by
  intro a b c ha hb hc
  let x := (span i).coord a
  let y := (span j).coord b
  let z := (span k).coord c
  have ex := (Span.param (width i) ha).2
  have ey := (Span.param (width j) hb).2
  have ez := (Span.param (width k) hc).2
  have hτ : (zD:ℝ)*Raw.angular (key i) (key k) a b c = pEval (source P l) Z a b c := by
    rw [hA,mul_div_cancel₀ _ (by positivity : (zD:ℝ) ≠ 0)]
  have hρ : (yD:ℝ)*localCost i j k a b c = pEval (source P h) Y x y z := by
    have hh := R.agreesR_sound h3 hB x y z
    simp only [Code.localR_eq,x,y,z,ex,ey,ez] at hh
    rw [hh,mul_div_cancel₀ _ (by positivity : (yD:ℝ) ≠ 0)]
  have hE : (A:ℝ)*xD = (B:ℝ)*yD := by exact_mod_cast e
  have hG : (C:ℝ)*1000^(3*P.n)*zD = (B:ℝ)*yD := by exact_mod_cast g
  have hm := move hC (width i) (width j) (width k) x y z
  simp only [x,y,z,ex,ey,ez] at hm
  rw [← hτ,← hρ] at hm
  rw [eq_div_iff (by positivity : (xD:ℝ) ≠ 0)]
  refine mul_left_cancel₀ (by positivity : (A:ℝ) ≠ 0) ?_
  linear_combination -(hm) + (localCost i j k a b c - Raw.angular (key i) (key k) a b c) * hE +
    Raw.angular (key i) (key k) a b c*hG

theorem via (he : key i = key j) (_hd : 0 < d) (hv : LocalMatch i j k P X d)
    {x y z : ℝ} (hx : In i x) (hy : In j y) (hz : In k z) (ht : 0 ≤ det x y z)
    (hp : 0 ≤ pEval P X ((span i).coord x) ((span j).coord y) ((span k).coord z)) :
    0 ≤ rowInsert.slack (side i x) (side j y) (side k z) :=
  ((div_nonneg hp (Nat.cast_nonneg _)).trans_eq (hv _ _ _ hx hy hz).symm).trans
    (bridge he hx hy hz ht)

theorem unordered (he : key i = key j) (hd : 0 < d) (hv : LocalMatch i j k P X d)
    (hs : Sign P X Y) (hc : ConeOK P Y d (span i) (span j) (span k)) : Proven i j k :=
  fun x y _z hx hy hz ht =>
    let ⟨hw,wa,wb,wc,eq⟩ := hc
    let ⟨rx,ex⟩ := Span.param wa hx
    let ⟨ry,ey⟩ := Span.param wb hy
    let ⟨rz,ez⟩ := Span.param wc hz
    via he hd hv hx hy hz ht (hs _ _ _ rx ry rz (negDet_le hw eq (by rw [ex,ey,ez];exact ht)))

def Half (i k : J) (all : Bool) :=
  ∀ x y z, In i x → In i y → In k z →
    (span i).coord x ≤ (span i).coord y →
    (all = true → (span i).coord y ≤ (span k).coord z) →
    0 ≤ det x y z → 0 ≤ rowInsert.slack (side i x) (side i y) (side k z)

variable {all : Bool}

theorem sorted (e : all = true → k = i) (h : Half i k all)
    {x y z : ℝ} (hx : In i x) (hy : In i y) (hz : In k z)
    (ht : 0 ≤ det x y z) (le : (span i).coord x ≤ (span i).coord y) :
    0 ≤ rowInsert.slack (side i x) (side i y) (side k z) :=
  if same : all = true then
    by
      have eq := e same
      subst k
      exact (le_total ((span i).coord y) ((span i).coord z)).elim
        (fun yz => h _ _ _ hx hy hz le (fun _ => yz) ht)
        (fun zy => (le_total ((span i).coord x) ((span i).coord z)).elim
          (fun xz => (h _ _ _ hx hz hy xz (fun _ => zy)
            (ht.trans_eq (show det x y z = det x z y by unfold det;ring))).trans_eq
              (rowInsert.swap23 _ _ _))
          (fun zx => (h _ _ _ hz hx hy zx (fun _ => le)
            (ht.trans_eq (det_rotate _ _ _).symm)).trans_eq (rowInsert.rotate _ _ _)))
  else h _ _ _ hx hy hz le (fun h => (same h).elim) ht

theorem ordered (e : all = true → k = i) (hd : 0 < d) (hv : LocalMatch i i k P X d)
    (hs : OrderSign all P X Y) (hc : ConeOK P Y d (span i) (span i) (span k)) :
    Proven i i k :=
  have h : Half i k all := fun _ _ _ hx hy hz hl hs' ht =>
    via rfl hd hv hx hy hz ht (hs.on_box hc hx hy hz hl hs' ht)
  fun x y _z hx hy hz ht =>
    (le_total ((span i).coord x) ((span i).coord y)).elim (sorted e h hx hy hz ht)
      (fun hyx => (sorted e h hy hx hz (ht.trans_eq (det_swap _ _ _)) hyx).trans_eq
        (rowInsert.swap12 _ _ _))

end T22.Pregraph.Insert.Fit
