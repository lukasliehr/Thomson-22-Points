import T22.TwoAdjust

/-! One nonnegative quadratic mixture for the entire interval
[0.435, 0.515]. The weights depend only on the anchor product. -/
noncomputable section
namespace T22.Two
open Real Rank Rank.TripleSum Finset ForceBern DrawingCounts
open Force (others)
open ForcePlain (w435 w475 w515)
open scoped RealInnerProductSpace

def full := Set.Icc (0.435:ℝ) 0.515
def xw (t : ℝ) := 1000*t-435
def yw (t : ℝ) := 515-1000*t
def wt₀ (t : ℝ) := 25*(yw t)^2+4*xw t*yw t
def wt₁ (t : ℝ) := 46*xw t*yw t+(xw t)^2
def wt₂ (t : ℝ) := 24*(xw t)^2
def blend (t : ℝ) (g : Witness → ℝ) :=
  wt₀ t * g w435 + wt₁ t * g w475 + wt₂ t * g w515

theorem endpoint₀ : w435 ∈ witnesses := List.mem_cons_self
theorem endpoint₁ : w475 ∈ witnesses := List.mem_cons_of_mem _ List.mem_cons_self
theorem endpoint₂ : w515 ∈ witnesses :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem weights {t : ℝ} (ht : t ∈ full) :
    0 ≤ wt₀ t ∧ 0 ≤ wt₁ t ∧ 0 ≤ wt₂ t ∧ wt₀ t + wt₁ t + wt₂ t = 160000 := by
  have x : 0 ≤ xw t := by unfold xw; linarith only [ht.1]
  have y : 0 ≤ yw t := by unfold yw; linarith only [ht.2]
  unfold wt₀ wt₁ wt₂
  exact ⟨by positivity, by positivity, by positivity, by unfold xw yw; ring⟩

theorem blend_neg {t : ℝ} (ht : t ∈ full) (g : Witness → ℝ) (h : ∀ w ∈ witnesses, g w < 0) :
    blend t g < 0 := by
  obtain ⟨a,b,c,d⟩ := weights ht
  have e := mul_nonpos_of_nonneg_of_nonpos a (h _ endpoint₀).le
  have f := mul_nonpos_of_nonneg_of_nonpos b (h _ endpoint₁).le
  have k := mul_nonpos_of_nonneg_of_nonpos c (h _ endpoint₂).le
  unfold blend
  by_cases x : 0 < wt₀ t
  · linarith only [mul_neg_of_pos_of_neg x (h _ endpoint₀),f,k]
  by_cases y : 0 < wt₁ t
  · linarith only [e,mul_neg_of_pos_of_neg y (h _ endpoint₁),k]
  have z : 0 < wt₂ t := by linarith only [d,x,y]
  linarith only [e,f,mul_neg_of_pos_of_neg z (h _ endpoint₂)]

theorem blend_mono {t : ℝ} (ht : t ∈ full) {g h : Witness → ℝ}
    (e : ∀ w ∈ witnesses, g w ≤ h w) : blend t g ≤ blend t h :=
  let ⟨a,b,c,_⟩ := weights ht
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left (e _ endpoint₀) a)
    (mul_le_mul_of_nonneg_left (e _ endpoint₁) b)) (mul_le_mul_of_nonneg_left (e _ endpoint₂) c)

def target (t a b v χ : ℝ) := blend t fun w => marked w t a b v χ
def Window : Prop :=
  ∀ t ∈ full, ∀ a ∈ interval, ∀ b ∈ interval, ∀ v : ℝ, v^2 = det t a b →
    (a ≤ 0.475 → 0 ≤ target t a b v 0) ∧
    (0.475 ≤ a → 0.475 ≤ b → 0 ≤ v → 0 ≤ target t a b v 1)

theorem exchange_side (t a b v χ : ℝ) :
    target t b a v χ = target t a b v χ := by
  have e (w : Witness) : marked w t b a v χ = marked w t a b v χ := by
    unfold marked slack adjust aperture vertical
    ring
  simp only [target,blend,e]

variable {Y : Config} {i j c : I} {n : V}

theorem blend_positive (ha : admissible Y) (hu : Force.Cap Y 0.795)
    (hc : neighbors Y i ∩ neighbors Y j = {c}) (ht : gram Y i j ∈ full)
    (hb : Window) (hv : 0 ≤ signed Y i j n c)
    (hd : ∀ k, signed Y i j n k ^ 2 = det (gram Y i j) (gram Y i k) (gram Y j k)) :
    0 ≤ blend (gram Y i j) (sumMarked Y i j c n) := by
  simp only [blend,sumMarked,mul_sum,← sum_add_distrib]
  refine sum_nonneg fun k hk => ?_
  have hki := (mem_erase.mp (mem_erase.mp hk).2).1
  have hkj := (mem_erase.mp hk).1
  let a := gram Y i k
  let b := gram Y j k
  let v := signed Y i j n k
  have ia := lohi ha hu hki.symm
  have ib := lohi ha hu hkj.symm
  have check := hb _ ht _ ia _ ib _ (hd k)
  have e : k = c ↔ 0.475 ≤ a ∧ 0.475 ≤ b := by
    rw [← mem_singleton,← hc,mem_inter,mem_neighbors,mem_neighbors]
    exact ⟨fun h => ⟨h.1.2,h.2.2⟩, fun h => ⟨⟨hki,h.1⟩,⟨hkj,h.2⟩⟩⟩
  by_cases h : k = c
  · rw [if_pos h]
    exact check.2 (e.mp h).1 (e.mp h).2 (h.symm ▸ hv)
  rw [if_neg h]
  by_cases h₁ : a ≤ 0.475
  · exact check.1 h₁
  have h₂ : b ≤ 0.475 := le_of_not_ge fun h₂ => h (e.mpr ⟨le_of_not_ge h₁,h₂⟩)
  have hd' : v ^ 2 = det (gram Y i j) b a := (hd k).trans (by unfold det a b; ring)
  exact (hb _ ht _ ib _ ia v hd').1 h₂ |>.trans_eq (exchange_side _ _ _ _ _)

theorem exclude_blend (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling)
    (ho : ∀ w ∈ witnesses, Ordinary w) (hij : i < j)
    (hc : neighbors Y i ∩ neighbors Y j = {c}) (ht : gram Y i j ∈ full)
    (hpos : 0 < 1 - gram Y i j ^ 2)
    (hb : Window) : False := by
  let ε := chooseSign (Y i) (Y j) (Y c)
  let z := oriented (Y i) (Y j) ε
  have he : ε^2 = 1 := sign_sq _ _ _
  have hv : 0 ≤ signed Y i j z c := mul_nonneg (sqrt_nonneg _) (normal_positive _ _ _)
  have hd (k : I) : signed Y i j z k ^ 2 = det (gram Y i j) (gram Y i k) (gram Y j k) :=
    projected_square (ha.2 i) (ha.2 j) (ha.2 k) he hpos
  have hg := blend_positive ha (Force.cap ha hs hu) hc ht hb hv hd
  have hm : c ∈ neighbors Y i ∩ neighbors Y j := hc.symm ▸ mem_singleton_self _
  obtain ⟨a,b⟩ := mem_inter.mp hm
  have hc' : c ∈ others i j :=
    mem_erase.mpr ⟨(mem_neighbors.mp b).1,mem_erase.mpr ⟨(mem_neighbors.mp a).1,mem_univ _⟩⟩
  exact hg.not_gt (blend_neg ht _ (fun w hw => negative ha hs hu hw (ho w hw) hij hc' hpos he))

theorem sorted_blend (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling)
    (ho : ∀ w ∈ witnesses, Ordinary w) (hb : Window) (hij : i < j)
    (ht : gram Y i j ∈ Set.Icc (0.435:ℝ) 0.515) : 2 ≤ common Y i j := by
  have one := Force.one ha hs hu i j hij.ne
    ⟨(by norm_num : (0.115:ℝ) ≤ 0.435).trans ht.1, ht.2.trans (by norm_num : (0.515:ℝ) ≤ 0.626)⟩
  by_contra bad
  have eq : common Y i j = 1 := by omega
  obtain ⟨c,hc⟩ := card_eq_one.mp eq
  have pos : 0 < 1 - gram Y i j ^ 2 := by nlinarith [ht.1,ht.2]
  exact exclude_blend ha hs hu ho hij hc ht pos hb

theorem by_window (ho : ∀ w ∈ witnesses, Ordinary w) (hb : Window)
    (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling) : Force.Two Y := by
  intro i j hij ht
  rcases lt_or_gt_of_ne hij with e|e
  · exact sorted_blend ha hs hu ho hb e ht
  · rw [Force.gram_symm Y i j] at ht
    rw [DrawingCounts.common,inter_comm]
    exact sorted_blend ha hs hu ho hb e ht

#print axioms by_window
end T22.Two
