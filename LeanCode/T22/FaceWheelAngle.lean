import T22.FaceFlags
import T22.PriceRelabel
import T22.PriceAzimuth

/-! Convert a signed wheel into an ordered cycle of azimuth differences. -/
noncomputable section
open Real Finset T22.Strong T22.Strong.Polar
open T22.Drawing.Angle (rad prodAt)
open scoped RealInnerProductSpace Classical
namespace T22.Drawing.Filter.Wheel
variable {Y : Config} {T : Atlas} {k : Label} {q : ℕ}
    (s : Wheel T k)

structure Polar (Y : Config) (s : Wheel T k) where
  φ : I → ℝ
  total : ∑ i, s.θ Y i = 2*π
  dist (i) : cos (s.θ Y i) = cos (φ i-φ (i+1))
  prod (i j) : cos (φ j-φ i)*(rad (s.u Y i)*rad (s.u Y j)) =
    ⟪Y (s.f i),Y (s.f j)⟫ - (s.u Y i)*(s.u Y j)

theorem polar (h : Census.State Y q) (he : Eligible T q) (sg : Signed Y T) :
    Nonempty (Polar Y s) :=
  have ⟨c⟩ := chart h.minimal.1 k
  have hf : Price.Fan Y q := Price.fan he sg
    (show Census.Iso q q (Equiv.refl _) from fun _ _ => rfl)
  let φ := fun i => c.φ (s.f i)
  have e (i) : Rank.Labels.edge q k (s.f i) = true := (he.encode _ _).mpr (s.edge i)
  have ⟨j,_,hm⟩ := exists_min_image univ φ univ_nonempty
  have low (a) (ea : Rank.Labels.edge q k a = true) : c.φ (s.f j) ≤ c.φ a :=
    have ⟨i,hi⟩ := s.covers a ((he.encode _ _).mp ea)
    (hm i (mem_univ _)).trans_eq (congrArg c.φ hi)
  have eq (i) : s.θ Y i = φ i - φ (i+1) + if i=j then 2*π else 0 :=
    have f : face q k (s.f (i+1)) (s.f i) = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨e _,e _⟩,
        (he.encode _ _).mpr (s.sector i).b.edge⟩
    by simpa only [φ,θ,s.injective.eq_iff] using
      Price.Fan.corner_arc h hf c f (e j) low (sg.orient (s.sector i))
  ⟨⟨φ,
    by
      have sum : ∑ i, φ (i+1) = ∑ i, φ i := Equiv.sum_comp (Equiv.addRight 1) _
      simp only [eq,sum_add_distrib,sum_sub_distrib,sum,sub_self,zero_add,sum_ite_eq',mem_univ,if_true],
    fun i => by rw [eq];split <;> simp,
    fun i j => by unfold u; rw [c.coslaw (s.f i) (s.f j),prodAt,add_sub_cancel_left,mul_comm]⟩⟩

theorem triangle_gap {i : I} (he : Eligible T q) (hc : Certified Y T q) (pol : Polar Y s)
    (a : s.w Y i = false) (b : s.w Y (i+1) = false) :
    Gap 0.475 0.795 (s.u Y i) (s.u Y (i+1)) (s.θ Y i) :=
  have hi (j) : s.u Y j ≤ 0.795 := hc.cap _ _ (he.sphere.ne (s.edge j))
  have hn := s.injective.ne (show i ≠ i+1 by exact (by decide : ∀ a : I, a ≠ a+1) i)
  have eq : cos (s.θ Y i)*(rad (s.u Y i)*rad (s.u Y (i+1))) =
      ⟪Y (s.f i),Y (s.f (i+1))⟫ - s.u Y i*s.u Y (i+1) :=
    by rw [pol.dist,← neg_sub,cos_neg]; exact pol.prod _ _
  ⟨arccos_nonneg _,eq.trans_le (by linarith only [hc.cap _ _ hn]),
    ⟨s.slot a,hi _⟩,⟨s.slot b,hi _⟩⟩

theorem arc_le {p q r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ π) (hb' : b ≤ π)
    (hx : cos a = cos (p-q)) (hy : cos b = cos (q-r)) : cos (a+b) ≤ cos (p-r) :=
  have eq : sin a = |sin (p-q)| :=
    (sq_eq_sq₀ (sin_nonneg_of_nonneg_of_le_pi ha ha') (abs_nonneg _)).mp
      (by rw [sq_abs,sin_sq,hx,sin_sq])
  have eq' : sin b = |sin (q-r)| :=
    (sq_eq_sq₀ (sin_nonneg_of_nonneg_of_le_pi hb hb') (abs_nonneg _)).mp
      (by rw [sq_abs,sin_sq,hy,sin_sq])
  by
    rw [cos_add,← sub_add_sub_cancel p q r,cos_add,hx,hy,eq,eq',← abs_mul]
    exact sub_le_sub le_rfl (le_abs_self _)

end T22.Drawing.Filter.Wheel
