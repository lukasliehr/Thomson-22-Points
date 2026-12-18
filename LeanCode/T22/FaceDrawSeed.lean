import T22.FaceTransfer
import T22.FaceDrawPerturb

open T22.Drawing T22.DrawingCounts Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace T22.FaceDraw

variable {Y : Config} {i j k l : L}

def Two (Y : Config) (i j k l : L) : Prop :=
  Adj Y i j ∧ Adj Y k l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

def Three (Y : Config) (i j k l : L) : Prop :=
  Adj Y i j ∧ Adj Y i k ∧ Adj Y j k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l

/-- An auxiliary realization with a generic apex. Incidence is always that
of the original threshold graph. -/
structure Seed (Y : Config) where
  Z : Config
  pair : ∀ i j, i ≠ j → vol apex (Z i) (Z j) ≠ 0
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → vol (Z i) (Z j) (Z k) ≠ 0
  two : ∀ i j k l, Two Y i j k l → Apart (Z i) (Z j) (-Z k) (-Z l)
  three : ∀ i j k l, Three Y i j k l → Apart (Z i) (Z j) (Z k) (-Z l)
  keeps : ∀ i j k, 0 < vol (Y i) (Y j) (Y k) → 0 < vol (Z i) (Z j) (Z k)

theorem adj_ne (h : Adj Y i j) : i ≠ j := (mem_neighbors.mp h).1.symm
theorem adj_bound (h : Adj Y i j) : 0.475 ≤ ⟪Y i,Y j⟫ := (mem_neighbors.mp h).2
theorem back (h : Adj Y i j) : Adj Y j i :=
  mem_neighbors.mpr ⟨adj_ne h, (adj_bound h).trans_eq (real_inner_comm _ _)⟩

theorem flat_pair {x y : V} (hx : ‖x‖ = 1) (hxy : 0.475 ≤ ⟪x,y⟫)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a • x + b • y = 0) : a+b = 0 := by
  have he' := congrArg (fun v : V => ⟪x,v⟫) he
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,inner_zero_right] at he'
  linarith [mul_le_mul_of_nonneg_left hxy hb]

theorem cone_norm {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : 0.475 ≤ ⟪x,y⟫) (hxz : 0.475 ≤ ⟪x,z⟫) (hyz : 0.475 ≤ ⟪y,z⟫)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0.475*(a+b+c)^2 + 0.525*(a^2+b^2+c^2) ≤ ‖a • x + b • y + c • z‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq x,real_inner_self_eq_norm_sq y,real_inner_self_eq_norm_sq z,
    real_inner_comm x y,real_inner_comm x z,real_inner_comm y z,hx,hy,hz]
  linarith only [mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hxz (mul_nonneg ha hc),mul_le_mul_of_nonneg_left hyz (mul_nonneg hb hc)]

theorem cone_excluded {x y z w : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hxy : 0.475 ≤ ⟪x,y⟫) (hxz : 0.475 ≤ ⟪x,z⟫) (hyz : 0.475 ≤ ⟪y,z⟫)
    (hxw : ⟪x,w⟫ ≤ 0.795) (hyw : ⟪y,w⟫ ≤ 0.795) (hzw : ⟪z,w⟫ ≤ 0.795)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : 0 < c ∨ 0 < d) (he : a • x + b • y + c • z = d • w) : False := by
  have h := cone_norm hx hy hz hxy hxz hyz ha hb hc
  have g := congrArg (fun t : V => ⟪t,w⟫) he
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at g
  have hu : d ≤ 0.795*(a+b+c) := by
    linarith only [g,mul_le_mul_of_nonneg_left hxw ha,mul_le_mul_of_nonneg_left hyw hb,
      mul_le_mul_of_nonneg_left hzw hc]
  rw [he,norm_smul,hw,Real.norm_of_nonneg hd,mul_one] at h
  exact
    have hn' : 0 < a+b+c := hn.elim (fun h' => by linarith) (fun h' => by linarith)
    by linarith only [h, pow_le_pow_left₀ hd hu 2, sq_pos_of_pos hn',
      sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem no_endpoint (hy : admissible Y) (g : Gaps Y) (ij : Adj Y i j) (ik : i ≠ k) (jk : j ≠ k)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (he : a • Y i + b • Y j = d • Y k) : False :=
  cone_excluded (hy.2 i) (hy.2 j) (hy.2 j) (hy.2 k) (adj_bound ij) (adj_bound ij)
    (by simp [hy.2]; norm_num) (g.cap _ _ ik).le (g.cap _ _ jk).le (g.cap _ _ jk).le
    ha hb le_rfl hd.le (Or.inr hd) (by simpa only [zero_smul,add_zero] using he)

theorem open_arc {x y : V} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ne : r • x + s • y ≠ 0) :
    OnArc x y (‖r • x + s • y‖⁻¹ • (r • x + s • y)) :=
  have hp := add_pos hr hs
  have hn := norm_pos_iff.mpr ne
  ⟨by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne'],
    r/(r+s), ‖r • x + s • y‖/(r+s),div_pos hr hp,
    (div_lt_one hp).mpr (lt_add_of_pos_right _ hs),div_pos hn hp,
    by rw [smul_smul,smul_add,smul_smul,smul_smul]; congr 2 <;> field_simp; ring⟩

theorem two_apart (hy : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (h : Two Y i j k l) : Apart (Y i) (Y j) (-Y k) (-Y l) := by
  intro a b c d ha hb hc hd hpos he
  have e : a • Y i + b • Y j = c • Y k + d • Y l := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_sub,sub_eq_zero] using he
  exact
    let ⟨h₁,h₂,hik,hil,hjk,hjl⟩ := h
    have hp : 0 < a+b :=
      lt_of_not_ge fun z =>
        have ha' : a = 0 := by linarith
        have hb' : b = 0 := by linarith
        have hf := flat_pair (hy.2 k) (adj_bound h₂) hc hd
          (by rw [← e,ha',hb',zero_smul,zero_smul,zero_add])
        by linarith
    have hq : 0 < c+d :=
      lt_of_not_ge fun z =>
        have hc' : c = 0 := by linarith
        have hd' : d = 0 := by linarith
        hp.ne' (flat_pair (hy.2 i) (adj_bound h₁) ha hb
          (by rw [e,hc',hd',zero_smul,zero_smul,zero_add]))
    have a' : 0 < a := lt_of_le_of_ne ha fun t => no_endpoint hy g h₂ hjk.symm hjl.symm hc hd
      (by linarith : 0 < b) (by simpa [← t] using e.symm)
    have b' : 0 < b := lt_of_le_of_ne hb fun t => no_endpoint hy g h₂ hik.symm hil.symm hc hd
      a' (by simpa [← t] using e.symm)
    have c' : 0 < c := lt_of_le_of_ne hc fun t => no_endpoint hy g h₁ hil hjl ha hb
      (by linarith : 0 < d) (by simpa [← t] using e)
    have d' : 0 < d := lt_of_le_of_ne hd fun t => no_endpoint hy g h₁ hik hjk ha hb
      c' (by simpa [← t] using e)
    have ne : a • Y i + b • Y j ≠ 0 :=
      fun z => hp.ne' (flat_pair (hy.2 i) (adj_bound h₁) ha hb z)
    nc i j k l (adj_ne h₁) hik hil hjk hjl (adj_ne h₂) (adj_bound h₁) (adj_bound h₂)
      _ (open_arc a' b' ne) (by rw [e]; exact open_arc c' d' (e ▸ ne))


theorem three_apart (hy : admissible Y) (g : Gaps Y)
    (h : Three Y i j k l) : Apart (Y i) (Y j) (Y k) (-Y l) := by
  intro a b c d ha hb hc hd hpos he
  have e : a • Y i + b • Y j + c • Y k = d • Y l := by
    simpa only [smul_neg,← sub_eq_add_neg,sub_eq_zero] using he
  exact
    let ⟨h₁,h₂,h₃,hil,hjl,hkl⟩ := h
    have hp : 0 < c ∨ 0 < d := by
      by_contra! hn
      have hc' := le_antisymm hn.1 hc
      have hd' := le_antisymm hn.2 hd
      have hf := flat_pair (hy.2 i) (adj_bound h₁) ha hb
        (by simpa [hc',hd'] using e)
      linarith
    let cap := fun i j ne => (g.cap i j ne).le
    cone_excluded (hy.2 i) (hy.2 j) (hy.2 k) (hy.2 l)
      (adj_bound h₁) (adj_bound h₂) (adj_bound h₃)
      (cap _ _ hil) (cap _ _ hjl) (cap _ _ hkl) ha hb hc hd hp e

theorem move_cont (Y : Config) (i : L) : Continuous (fun t => move Y t i) := by
  unfold move
  fun_prop
@[simp] theorem move_zero (Y : Config) (i : L) : move Y 0 i = Y i := by simp [move]

theorem perturbed (hy : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475) :
    Nonempty (Seed Y) := by
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → vol apex (move Y t i) (move Y t j) ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun ne => generic_pair Y ne
  exact
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        vol (move Y t i) (move Y t j) (move Y t k) ≠ 0 :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
        eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
          generic_triple Y a b c
    have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l, Two Y i j k l →
        Apart (move Y t i) (move Y t j) (-move Y t k) (-move Y t l) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun l => eventually_all.mpr fun h =>
          apart_open (move_cont Y i) (move_cont Y j) (move_cont Y k).neg (move_cont Y l).neg
            (by simpa using two_apart hy g nc h)
    have h4 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k l, Three Y i j k l →
        Apart (move Y t i) (move Y t j) (move Y t k) (-move Y t l) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun l => eventually_all.mpr fun h =>
          apart_open (move_cont Y i) (move_cont Y j) (move_cont Y k) (move_cont Y l).neg
            (by simpa using three_apart hy g h)
    have h5 : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j k, 0 < vol (Y i) (Y j) (Y k) →
        0 < vol (move Y t i) (move Y t j) (move Y t k) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
        eventually_all.mpr fun h =>
          (show ∀ᶠ t in 𝓝 (0:ℝ), 0 < vol (move Y t i) (move Y t j) (move Y t k) from
            (isOpen_lt continuous_const
              (show Continuous (fun t => vol (move Y t i) (move Y t j) (move Y t k))
                by unfold vol move; fun_prop)).mem_nhds (by simpa using h)).filter_mono
              nhdsWithin_le_nhds
    let ⟨t,e,f,g,h,k⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
    ⟨⟨move Y t,e,f,g,h,k⟩⟩

end T22.FaceDraw
