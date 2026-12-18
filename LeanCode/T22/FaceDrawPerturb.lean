import T22.FaceDrawDet
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! A generic auxiliary drawing of the fixed graph. The perturbation does
not alter which pairs are called contacts. -/
noncomputable section
open Filter Topology
namespace T22.FaceDraw

abbrev L := Fin 22

def offset (i : L) : V := !₂[1,(i.val:ℝ),(i.val:ℝ)^2]
def move (Y : Config) (t : ℝ) (i : L) := Y i + t • offset i

theorem offset_pair {i j : L} (h : i ≠ j) : vol apex (offset i) (offset j) ≠ 0 := by
  simp [vol,apex,offset]
  exact sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h.symm))

theorem offset_triple {i j k : L} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vol (offset i) (offset j) (offset k) ≠ 0 := by
  simp [vol,offset]
  exact
    have ne {x y : L} (h : x ≠ y) : (y.val:ℝ) - x.val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h.symm))
    (by
      convert! mul_ne_zero (mul_ne_zero (ne hij) (ne hik)) (ne hjk) using 1
      ring)

theorem lift_ne (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c+t*f t ≠ 0 := by
  by_cases e : c = 0
  · exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and h).mono
      (fun t ht => by rw [e,zero_add]; exact mul_ne_zero ht.1.ne' ht.2)
  · exact ((show ContinuousAt (fun t => c+t*f t) 0 by fun_prop).eventually_ne
      (by simpa using e)).filter_mono nhdsWithin_le_nhds

theorem expand_vol (x y z a b c : V) (t : ℝ) :
    vol (x+t•a) (y+t•b) (z+t•c) =
    vol x y z + t*((vol a y z + vol x b z + vol x y c) +
      t*((vol a b z + vol a y c + vol x b c) + t*vol a b c)) := by
  simp [vol]
  ring

theorem generic_pair (Y : Config) {i j : L} (h : i ≠ j) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), vol apex (move Y t i) (move Y t j) ≠ 0 := by
  have e (t : ℝ) : vol apex (move Y t i) (move Y t j) =
      vol apex (Y i) (Y j) + t*((vol apex (offset i) (Y j) + vol apex (Y i) (offset j)) +
        t*vol apex (offset i) (offset j)) := by
    simp [move,vol]
    ring
  simp only [e]
  exact lift_ne _ (by fun_prop) (lift_ne _ continuous_const (Eventually.of_forall (fun _ => offset_pair h)))

theorem generic_triple (Y : Config) {i j k : L} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), vol (move Y t i) (move Y t j) (move Y t k) ≠ 0 := by
  simp only [move, expand_vol]
  exact lift_ne _ (by fun_prop)
    (lift_ne _ (by fun_prop) (lift_ne _ continuous_const (Eventually.of_forall (fun _ =>
      offset_triple hij hik hjk))))

def Apart (x y z w : V) : Prop :=
  ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 < a+b+c+d →
    a • x + b • y + c • z + d • w ≠ 0


theorem normalize {x y z w : V} (h : ∀ r ∈ Set.Icc (0 : Fin 4 → ℝ) 1,
    (r 0 + r 1 + r 2 + r 3 ≠ 1) ∨ r 0 • x + r 1 • y + r 2 • z + r 3 • w ≠ 0) :
    Apart x y z w := by
  intro a b c d ha hb hc hd hp e
  let v : Fin 4 → ℝ := ![a,b,c,d]
  exact
    let T := a+b+c+d
    let r : Fin 4 → ℝ := fun i => T⁻¹ * v i
    have hr : r ∈ Set.Icc (0 : Fin 4 → ℝ) 1 :=
      ⟨fun i => by fin_cases i <;> simp [r,v,T] <;> positivity,
       fun i => (inv_mul_le_iff₀ hp).mpr
         (by fin_cases i <;> simp [v] <;> linarith)⟩
    (h r hr).elim
      (fun h' => h' (by
        change T⁻¹*a + T⁻¹*b + T⁻¹*c + T⁻¹*d = 1
        rw [← mul_add,← mul_add,← mul_add,inv_mul_cancel₀ hp.ne']))
      (fun h' => h' (by
        change (T⁻¹*a) • x + (T⁻¹*b) • y + (T⁻¹*c) • z + (T⁻¹*d) • w = 0
        simp only [mul_smul, ← smul_add, e, smul_zero]))

theorem apart_open {x y z w : ℝ → V} (hx : Continuous x) (hy : Continuous y)
    (hz : Continuous z) (hw : Continuous w) (h : Apart (x 0) (y 0) (z 0) (w 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Apart (x t) (y t) (z t) (w t) := by
  let U : Set (ℝ × (Fin 4 → ℝ)) := {p |
    p.2 0 + p.2 1 + p.2 2 + p.2 3 ≠ 1 ∨
    p.2 0 • x p.1 + p.2 1 • y p.1 + p.2 2 • z p.1 + p.2 3 • w p.1 ≠ 0}
  have hopen : IsOpen U :=
    (isOpen_ne_fun (f := fun p : ℝ × (Fin 4 → ℝ) => p.2 0 + p.2 1 + p.2 2 + p.2 3)
      (by fun_prop) (continuous_const (y := 1))).union
    (isOpen_ne_fun (f := fun p : ℝ × (Fin 4 → ℝ) =>
      p.2 0 • x p.1 + p.2 1 • y p.1 + p.2 2 • z p.1 + p.2 3 • w p.1)
      (by fun_prop) (continuous_const (y := 0)))
  have he : ({0} : Set ℝ) ×ˢ Set.Icc (0 : Fin 4 → ℝ) 1 ⊆ U := by
    rintro ⟨t,r⟩ ⟨(ht : t = 0),hr⟩
    exact
      have hr₀ : ∀ i, 0 ≤ r i := hr.1
      have h' : (r 0+r 1+r 2+r 3 ≠ 1) ∨ _ :=
        or_iff_not_imp_left.mpr fun hn =>
          h _ _ _ _ (hr₀ 0) (hr₀ 1) (hr₀ 2) (hr₀ 3) (by rw [not_ne_iff.mp hn]; norm_num)
      ht.symm ▸ h'
  exact
    let ⟨u,v,hu,_,h₀,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hopen he
    (show ∀ᶠ t in 𝓝 (0:ℝ), Apart (x t) (y t) (z t) (w t) from
      Filter.Eventually.mono (p := fun t => t ∈ u) (hu.mem_nhds (h₀ (Set.mem_singleton 0)))
        (fun t ht => normalize fun r hr => hsub (show (t,r) ∈ u ×ˢ v from ⟨ht,hv hr⟩))).filter_mono
        nhdsWithin_le_nhds

end T22.FaceDraw
