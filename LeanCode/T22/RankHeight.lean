import T22.RankCharts
import T22.State
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef

/-! The geometric completion supplies a common supporting plane and allows
at most one sub-threshold side per triangle. -/
noncomputable section
namespace T22.Rank.Sides
open scoped RealInnerProductSpace Classical
open Labels Census

theorem shift_psd {A : Fin 3 → V} {v : V} {d s : ℝ}
    (hv : ‖v‖ = 1) (h : s ≤ d^2) (he : ∀ i, ⟪v,A i⟫ = d) :
    Matrix.PosSemidef (Matrix.of fun i j => ⟪A i, A j⟫ - s) :=
  let Q := fun i => A i - d • v
  let e := fun _ : Fin 3 => (1:ℝ)
  have hs := (Matrix.posSemidef_gram ℝ Q).add
    ((Matrix.posSemidef_vecMulVec_self_star e).smul (sub_nonneg.mpr h))
  have eq : Matrix.of (fun i j => ⟪A i,A j⟫ - s) =
      Matrix.gram ℝ Q + (d^2-s) • Matrix.vecMulVec e (star e) :=
    Matrix.ext fun i j => by
      simp [Matrix.vecMulVec, Q, e, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, he, hv, norm_smul, show ⟪A i,v⟫ = d from (real_inner_comm _ _).trans (he i)]
      ring
  eq.symm ▸ hs

theorem shift_det {a b c v : V} {d : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hv : ‖v‖ = 1) (hd : 0.817 < d)
    (h1 : ⟪v,a⟫ = d) (h2 : ⟪v,b⟫ = d) (h3 : ⟪v,c⟫ = d) :
    0 ≤ det (0.817^2) ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ :=
  have h : Matrix.PosSemidef (Matrix.of fun i j =>
      ⟪(![a,b,c] : Fin 3 → V) i, (![a,b,c] : Fin 3 → V) j⟫ - 0.817^2) :=
    shift_psd (A := ![a,b,c]) hv (pow_le_pow_left₀ (by norm_num) hd.le 2)
      (by intro i; fin_cases i <;> first | exact h1 | exact h2 | exact h3)
  h.det_nonneg.trans_eq (by
    simp [Matrix.det_fin_three, ha, hb, hc, det, real_inner_comm a b, real_inner_comm a c,
      real_inner_comm b c]
    ring)

theorem ordinary_det {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    0 ≤ det 0 ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ :=
  (CAP.ThreePoint.gram_nonneg a b c ha hb hc).trans_eq (by unfold det; ring)

theorem Side.contained {x : Side} (h : x.allowed) : (Band.original x.e).contains x.t := by
  cases e : x.e <;>
    simp [Side.allowed, e, Band.original, Band.contains, Band.lo, Band.den, Band.step] at h ⊢ <;>
      constructor <;> linarith

def Mixed (x y z : Side) :=
  (x.e = true → y.e = true → z.e = true → False)

theorem Checked.nonfull (h : Checked) (x y z : Side) (hm : Mixed x y z)
    (ha : x.allowed) (hb : y.allowed) (hc : z.allowed) (hd : 0 ≤ det 0 x.t y.t z.t) :
    0 ≤ slack x y z :=
  have aux : Proven (Band.original x.e) (Band.original y.e) (Band.original z.e) 0 := by
    cases e : x.e <;> cases f : y.e <;> cases g : z.e
    · exact h.zero
    · exact h.one
    · exact h.one.swap23
    · exact h.two
    · exact h.one.swap23.swap12
    · exact h.two.swap12
    · exact h.two.swap12.swap23
    · exact False.elim (hm e f g)
  have back (a : Side) : Side.mk (Band.original a.e).mesh a.t = a := by
    cases a with | mk b t => cases b <;> rfl
  by simpa only [back] using!
    aux _ _ _ (Side.contained ha) (Side.contained hb) (Side.contained hc) hd

theorem strong {x : ℝ} (h : 0.475 ≤ x) (u : x ≤ 0.795) : Band.strong.contains x := by
  norm_num [Band.contains, Band.lo, Band.den, Band.step]
  constructor <;> linarith

theorem wide {x : ℝ} (h : 0.334978 ≤ x) (u : x ≤ 0.795) : Band.edge.contains x := by
  norm_num [Band.contains, Band.lo, Band.den, Band.step]
  constructor <;> linarith

variable {Y : Config} {q : ℕ} {i j k : Label}

theorem Checked.full (h : Checked) (hy : State Y q)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (ij : edge q i j = true) (ik : edge q i k = true) (jk : edge q j k = true) :
    0 ≤ slack (side q Y i j) (side q Y i k) (side q Y j k) :=
  let ha := hy.minimal.1
  let ⟨v,d,hv,hd,h1,h2,h3,_⟩ := hy.height i j k ij ik jk
  have hs := shift_det (ha.2 _) (ha.2 _) (ha.2 _) hv hd h1 h2 h3
  have x := hy.cap _ _ a
  have y := hy.cap _ _ b
  have z := hy.cap _ _ c
  have ji := (edge_swap q j i).trans ij
  have ki := (edge_swap q k i).trans ik
  have kj := (edge_swap q k j).trans jk
  by
    simp only [side, TripleSum.gram, ij, ik, jk]
    exact if hx : ⟪Y i,Y j⟫ < 0.475 then
      h.three _ _ _ (wide (hy.edgeLo _ _ ij) x)
        (strong (hy.independent i j k ij ik jk hx) y)
        (strong (hy.independent j i k ji jk ik (by rwa [real_inner_comm])) z) hs
    else if hy' : ⟪Y i,Y k⟫ < 0.475 then
      h.three.swap12 _ _ _ (strong (le_of_not_gt hx) x) (wide (hy.edgeLo _ _ ik) y)
        (strong ((hy.independent k i j ki kj ij (by rwa [real_inner_comm])).trans_eq (real_inner_comm _ _)) z) hs
    else
      h.three.swap12.swap23 _ _ _ (strong (le_of_not_gt hx) x) (strong (le_of_not_gt hy') y)
         (wide (hy.edgeLo _ _ jk) z) hs

theorem Checked.four (h : Checked) (hy : State Y q) : TripleSum.Four q Y :=
  let ha := hy.minimal.1
  complete ha hy.toMesh fun i j k hij hjk =>
    have hik := hij.trans hjk
    if hm : Mixed (side q Y i j) (side q Y i k) (side q Y j k) then
      h.nonfull _ _ _ hm (allowed ha hy.toMesh hij.ne) (allowed ha hy.toMesh hik.ne)
        (allowed ha hy.toMesh hjk.ne) (ordinary_det (ha.2 _) (ha.2 _) (ha.2 _))
    else
      h.full hy hij.ne hik.ne hjk.ne
        (by by_contra n; exact hm (fun e _ _ => n e))
        (by by_contra n; exact hm (fun _ e _ => n e))
        (by by_contra n; exact hm (fun _ _ e => n e))

end T22.Rank.Sides
