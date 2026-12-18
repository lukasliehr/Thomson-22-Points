import T22.FaceWheelAngle
import T22.FaceDirect
noncomputable section
open Real Finset T22.FaceDraw
open T22.Drawing.Angle (rad)
open scoped RealInnerProductSpace Classical
namespace T22.Drawing.Filter.Wheel
variable {Y : Config} {T : Atlas} {k i j m n : Label} {q : ℕ}

theorem paired (ha : admissible Y) (he : Eligible T q) (hc : Certified Y T q)
    (sg : Signed Y T) (a : T.Tri k i j) (b : T.Tri k m i)
    (weak : ⟪Y k,Y i⟫ < 0.475) :
    1.3606 ≤ Strong.corner Y i j k + Strong.corner Y m i k :=
  have ki := a.a.edge
  have kj := he.sphere.rev a.c.edge
  have km := b.a.edge
  have ij := a.b.edge
  have im := he.sphere.rev b.b.edge
  have i0 := sg.orient a
  have m0 := sg.orient b
  have e : ⟪Y i,Y k⟫ < 0.475 := (real_inner_comm _ _).trans_lt weak
  have t : ⟪Y k,Y i⟫ ∈ Set.Icc (0.334978:ℝ) 0.475 :=
    ⟨hc.edgeLo _ _ ((he.encode _ _).mpr ki),weak.le⟩
  have uj : ⟪Y k,Y j⟫ ∈ Set.Icc (0.515:ℝ) 0.795 :=
    ⟨(sharp he hc kj ki (he.sphere.rev ij) weak).le,hc.cap _ _ (he.sphere.ne kj)⟩
  have vj : ⟪Y i,Y j⟫ ∈ Set.Icc (0.515:ℝ) 0.795 :=
    ⟨(sharp he hc ij (he.sphere.rev ki) (he.sphere.rev kj) e).le,hc.cap _ _ (he.sphere.ne ij)⟩
  have um : ⟪Y k,Y m⟫ ∈ Set.Icc (0.515:ℝ) 0.795 :=
    ⟨(sharp he hc km ki b.b.edge weak).le,hc.cap _ _ (he.sphere.ne km)⟩
  have vm : ⟪Y i,Y m⟫ ∈ Set.Icc (0.515:ℝ) 0.795 :=
    ⟨(sharp he hc im (he.sphere.rev ki) (he.sphere.rev km) e).le,hc.cap _ _ (he.sphere.ne im)⟩
  have ⟨_,_,hn,hd,nk,ni,nj,opp⟩ := hc.height _ _ _ ki kj ij
  have ⟨_,_,hn',hd',nk',ni',nm,_⟩ := hc.height _ _ _ ki km im
  have hh := balance (ha.2 k) (ha.2 i) (by linarith only [t.1])
    hd nk ni nj (opp weak m km im) i0 m0
  have hc₁ := weighted t uj vj (nonneg (ha.2 k) (ha.2 i) (ha.2 j) hn hd nk ni nj)
    i0 (gram_vol (ha.2 k) (ha.2 i) (ha.2 j))
  have hc₂ := weighted t um vm (nonneg (ha.2 k) (ha.2 i) (ha.2 m) hn' hd' nk' ni' nm)
    m0 (by rw [vol_swap,neg_sq,gram_vol (ha.2 k) (ha.2 i) (ha.2 m)])
  have e₁ : Strong.corner Y i j k = Strong.angle ⟪Y i,Y j⟫ ⟪Y k,Y i⟫ ⟪Y k,Y j⟫ :=
    by rw [Strong.corner,real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)]
  have e₂ : Strong.corner Y m i k = Strong.angle ⟪Y i,Y m⟫ ⟪Y k,Y i⟫ ⟪Y k,Y m⟫ := by
    simp only [Strong.corner,Strong.angle,real_inner_comm (Y i) (Y m),
      real_inner_comm (Y k) (Y m),real_inner_comm (Y k) (Y i),mul_comm]
  by linarith only [hc₁,hc₂,e₁,e₂,hh]

variable (s : Wheel T k)

theorem clearPair (he : Eligible T q) (i : I) :
    ¬ T.edge (s.f (i-1)) (s.f (i+1)) :=
  fun e => no_four he.sphere he.tri (s.edge i) (s.edge (i-1)) (s.edge (i+1))
    (s.prev i).b.edge (he.sphere.rev (s.sector i).b.edge) e

theorem qGap (he : Eligible T q) (hc : Certified Y T q) (pol : Polar Y s)
    (i : I) (w : s.w Y i = true) :
    Gap 0.515 0.475 (s.u Y (i-1)) (s.u Y (i+1)) (s.θ Y (i-1)+s.θ Y i) :=
  have hl := sharp he hc (s.edge (i-1)) (s.edge i) (he.sphere.rev (s.prev i).b.edge) (s.weak w)
  have hu := sharp he hc (s.edge (i+1)) (s.edge i) (s.sector i).b.edge (s.weak w)
  have h (j) := hc.cap _ _ (he.sphere.ne (s.edge j))
  have hb : 0 ≤ rad (s.u Y (i-1))*rad (s.u Y (i+1)) :=
    mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have l : cos (s.θ Y (i-1)) = cos (pol.φ (i-1)-pol.φ i) :=
    by simpa only [sub_add_cancel] using pol.dist (i-1)
  have hcos := arc_le (arccos_nonneg _) (arccos_nonneg _) (arccos_le_pi _) (arccos_le_pi _) l (pol.dist i)
  have hr : cos (pol.φ (i-1)-pol.φ (i+1)) * (rad (s.u Y (i-1))*rad (s.u Y (i+1))) =
      ⟪Y (s.f (i-1)),Y (s.f (i+1))⟫ - s.u Y (i-1)*s.u Y (i+1) :=
    by rw [← neg_sub,cos_neg]; exact pol.prod _ _
  have lo := hc.strict _ _ (s.injective.ne ((by decide : ∀ j : I, j-1 ≠ j+1) i)) (s.clearPair he i)
  ⟨add_nonneg (arccos_nonneg _) (arccos_nonneg _),
    (mul_le_mul_of_nonneg_right hcos hb).trans (hr.trans_le (by linarith only [lo])),
    ⟨hl.le,h _⟩,⟨hu.le,h _⟩⟩

end T22.Drawing.Filter.Wheel
