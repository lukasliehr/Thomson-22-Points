import T22.MomentDomain
import T22.LocalStrongWind
import T22.FaceLinear
import T22.RankHeight

/-! Exact four-label determinant localizers. Separate concavity reduces
the volume floor to sixteen rational triples. No determinant expansion
of the entire four-by-four matrix is needed. -/
noncomputable section
namespace T22.Moment.Minor
open scoped RealInnerProductSpace
open Strong Census Rank.Labels FaceDraw

def Δ (x y z : ℝ) := 1+2*x*y*z-x^2-y^2-z^2

theorem swap (x y z : ℝ) : Δ x y z = Δ y x z := by unfold Δ; ring

theorem rev (x y z : ℝ) : Δ x y z = Δ z y x := by unfold Δ; ring

theorem first {x a b y z : ℝ} (h : x ∈ Set.Icc a b) (ab : a < b)
    (l : 0.047 ≤ Δ a y z) (u : 0.047 ≤ Δ b y z) : 0.047 ≤ Δ x y z :=
  have k := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
  le_of_mul_le_mul_left
    (calc
      (b-a)*0.047 = (b-x)*0.047+(x-a)*0.047 := by ring
      _ ≤ (b-x)*Δ a y z+(x-a)*Δ b y z := add_le_add
        (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h.2))
        (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h.1))
      _ ≤ (b-a)*Δ x y z := by
        unfold Δ
        linarith only [mul_nonneg (sub_nonneg.mpr ab.le) k]) (sub_pos.mpr ab)

theorem second {y a b x z : ℝ} (h : y ∈ Set.Icc a b) (ab : a < b)
    (l : 0.047 ≤ Δ x a z) (u : 0.047 ≤ Δ x b z) : 0.047 ≤ Δ x y z :=
  (first h ab (l.trans_eq (swap _ _ _)) (u.trans_eq (swap _ _ _))).trans_eq (swap _ _ _)

theorem third {z a b x y : ℝ} (h : z ∈ Set.Icc a b) (ab : a < b)
    (l : 0.047 ≤ Δ x y a) (u : 0.047 ≤ Δ x y b) : 0.047 ≤ Δ x y z :=
  (first h ab (l.trans_eq (rev _ _ _)) (u.trans_eq (rev _ _ _))).trans_eq (rev _ _ _)

theorem contact {x y z : ℝ} (a : x ∈ Set.Icc (0.475:ℝ) 0.795)
    (b : y ∈ Set.Icc (0.475:ℝ) 0.795) (c : z ∈ Set.Icc (0.475:ℝ) 0.795) :
    0.047 ≤ Δ x y z :=
  first a (by norm_num)
    (second b (by norm_num) (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ]))
      (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ])))
    (second b (by norm_num) (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ]))
      (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ])))

theorem inserted {x y z : ℝ} (a : x ∈ Set.Icc (0.334978:ℝ) 0.475)
    (b : y ∈ Set.Icc (0.515:ℝ) 0.795) (c : z ∈ Set.Icc (0.515:ℝ) 0.795) :
    0.047 ≤ Δ x y z :=
  first a (by norm_num)
    (second b (by norm_num) (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ]))
      (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ])))
    (second b (by norm_num) (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ]))
      (third c (by norm_num) (by norm_num [Δ]) (by norm_num [Δ])))

variable {q : ℕ} {Y : Config} {i j k l : Vertex}

theorem volume_floor (s : State Y q) (hg : Drawing.Gaps Y)
    (ij : edge q i j = true) (ik : edge q i k = true) (jk : edge q j k = true) :
    0.047 ≤ vol (Y i) (Y j) (Y k) ^ 2 :=
  have h₁ := s.cap i j (Price.different ij)
  have h₂ := s.cap i k (Price.different ik)
  have h₃ := s.cap j k (Price.different jk)
  have ji := (Rank.edge_swap q j i).trans ij
  have ki := (Rank.edge_swap q k i).trans ik
  have kj := (Rank.edge_swap q k j).trans jk
  have e : Δ ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ = vol (Y i) (Y j) (Y k)^2 := by
    rw [detGram,Δ]
    simp only [real_inner_self_eq_norm_sq,s.minimal.1.2,one_pow,one_mul]
    ring
  have fl : 0.047 ≤ Δ ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
    if hx : ⟪Y i,Y j⟫ < 0.475 then
      inserted ⟨s.edgeLo _ _ ij,hx.le⟩ ⟨Interval.triangle_rim s hg ij ik jk hx,h₂⟩
        ⟨Interval.triangle_rim s hg ji jk ik ((real_inner_comm _ _).trans_lt hx),h₃⟩
    else if hy : ⟪Y i,Y k⟫ < 0.475 then
      (inserted ⟨s.edgeLo _ _ ik,hy.le⟩ ⟨Interval.triangle_rim s hg ik ij kj hy,h₁⟩
        ⟨(Interval.triangle_rim s hg ki kj ij ((real_inner_comm _ _).trans_lt hy)).trans_eq
          (real_inner_comm _ _),h₃⟩).trans_eq (swap _ _ _)
    else if hz : ⟪Y j,Y k⟫ < 0.475 then
      (inserted ⟨s.edgeLo _ _ jk,hz.le⟩
        ⟨(Interval.triangle_rim s hg kj ki ji ((real_inner_comm _ _).trans_lt hz)).trans_eq
          (real_inner_comm _ _),h₂⟩
        ⟨(Interval.triangle_rim s hg jk ji ki hz).trans_eq (real_inner_comm _ _),h₁⟩).trans_eq
          (rev _ _ _)
    else contact ⟨le_of_not_gt hx,h₁⟩ ⟨le_of_not_gt hy,h₂⟩ ⟨le_of_not_gt hz,h₃⟩
  fl.trans_eq e

theorem signed_bound {v w : ℝ} (h : v*w < 0) (hv : 0.047 ≤ v^2)
    (hw : 0.047 ≤ w^2) : 0.047 ≤ -(v*w) :=
  have e : (0.047:ℝ)^2 ≤ (-(v*w))^2 :=
    by rw [neg_sq,mul_pow,sq (0.047:ℝ)]; exact mul_le_mul hv hw (by norm_num) (sq_nonneg _)
  le_of_sq_le_sq e (neg_nonneg.mpr h.le)

theorem cofactor_bound (s : State Y q) (hg : Drawing.Gaps Y)
    (a : face q i j k = true) (b : face q i j l = true)
    (h : vol (Y i) (Y j) (Y k) * vol (Y i) (Y j) (Y l) < 0) :
    0.047 ≤ -(vol (Y i) (Y j) (Y k) * vol (Y i) (Y j) (Y l)) :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using a
  let ⟨⟨_,il⟩,jl⟩ := show (edge q i j = true ∧ edge q i l = true) ∧ edge q j l = true
    from by simpa only [face,Bool.and_eq_true] using b
  signed_bound h (volume_floor s hg ij ik jk) (volume_floor s hg ij il jl)

def cof (a b c d : V) :=
  -(⟪a,a⟫*⟪b,b⟫*⟪c,d⟫ - ⟪a,a⟫*⟪b,d⟫*⟪c,b⟫ - ⟪a,b⟫*⟪b,a⟫*⟪c,d⟫ +
    ⟪a,b⟫*⟪b,d⟫*⟪c,a⟫ + ⟪a,d⟫*⟪b,a⟫*⟪c,b⟫ - ⟪a,d⟫*⟪b,b⟫*⟪c,a⟫)

set_option maxHeartbeats 800000 in
theorem cof_eq (a b c d : V) :
    cof a b c d = -(vol a b c * vol a b d) := by
  simp only [cof,Face.inner_xyz,vol]
  ring

theorem solid (s : State Y q) (hf : Full Y q) (hv : Drawing.Numerical Y)
    (a : face q i j k = true) (b : face q i j l = true) (ne : k ≠ l) :
    0 ≤ cof (Y i) (Y j) (Y k) (Y l) - 0.047 :=
  sub_nonneg.mpr ((cofactor_bound s hv.gaps a b (Polar.opposite s hf hv.crossing j i a b ne)).trans_eq
    (cof_eq _ _ _ _).symm)

end T22.Moment.Minor
