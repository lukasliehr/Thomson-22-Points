import T22.RankMarkedPlane

/-! Evaluate a checked marked comparison on an arbitrary geometric
state with its certified domains and forced insertions. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open CAP.ThreePoint Unordered Moment.MarkCharge
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

variable {g : Marked} {b : Bank} {E : Extra} {Y : Config} {i j k : Label}

theorem all_splits (h : g.pass b E i j k = true) (hf : Strong.face g.q i j k = true) :
    ∀ p, g.tested b E i j k p = true := by
  simp only [pass,if_pos hf,Bool.and_eq_true] at h
  intro p
  cases p with
  | none => exact h.1
  | some p =>
    fin_cases p
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

def contribution (g : Marked) (E : Extra) (Y : Config) (i j k : Label) :=
  if Strong.face g.q i j k then eval (triple g.word Y i j k)
    (E.poly g.q g.word i j k (split Y i j k))
  else 0

theorem comparison (rows : validStore g.rows = true) (blank : g.empty = true)
    (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word)
    (ij : i < j) (jk : j < k) (h : g.pass b E i j k = true) :
    g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
      Q b g.word Y i j k + g.contribution E Y i j k := by
  let x := triple g.word Y i j k
  let u := (segment g.word i j).affine 0
  let v := (segment g.word i k).affine 1
  let w := (segment g.word j k).affine 2
  have d : Distinct3 i j k := ⟨ij.ne,(ij.trans jk).ne,jk.ne⟩
  have hx : Cube x := fun t => by
    fin_cases t
    · exact (segment g.word i j).cube (s.domain i j ij)
    · exact (segment g.word i k).cube (s.domain i k (ij.trans jk))
    · exact (segment g.word j k).cube (s.domain j k jk)
  have hu : eval x u = ⟪Y i,Y j⟫ := (segment g.word i j).eval_affine rfl
  have hv : eval x v = ⟪Y i,Y k⟫ := (segment g.word i k).eval_affine rfl
  have hw : eval x w = ⟪Y j,Y k⟫ := (segment g.word j k).eval_affine rfl
  obtain ⟨F,hf,hn⟩ := g.triangle_eq rows d
  have nonneg := hn x hx (determinant_nonneg s.s.minimal.1 x i j k hu hv hw)
  have base := hf.plus (pack3_eq g.layout (adjust b i j k))
  have basic := ((map_sub (eval x) _ _).trans_le (sub_le_self _ nonneg)).trans_eq
    (g.forms.eval_triplePoly Y x i j k hu hv hw)
  by_cases face : Strong.face g.q i j k = true
  · let p := split Y i j k
    have ht := all_splits h face p
    have hp := allowed_actual s f ij jk face
    rw [tested,show allowed g.word i j k p = true from hp,Bool.not_true,Bool.false_or] at ht
    obtain ⟨H,hm,hpos⟩ := plane s.s face x hu hv hw
    have hm' := (((base.minus hm).plus (weak_model g b i j k p)).plus
      (E.models g.layout g.q g.word i j k p))
    have h₀ := pay_bound (g := g) hm' ht hx
    rw [map_add,map_add,map_sub,map_add] at h₀
    rw [contribution,if_pos face,split_transfer (g := g) b _ s.s face ij jk]
    unfold credit Ledger.rawTriple
    rw [← add_assoc (tri (g.forms.roots Y) (g.forms.shares Y) i j k)]
    exact h₀.trans (add_le_add_left (add_le_add_left
      ((sub_le_self _ hpos).trans (add_le_add_left basic _)) _) _)
  · rw [contribution,if_neg face,add_zero]
    rw [pass,if_neg face] at h
    obtain ⟨hzero,h'⟩ := Bool.and_eq_true_iff.mp h
    rcases Bool.or_eq_true_iff.mp h' with e|e
    · exact free_bound blank hzero e ij jk Y
    · have h₀ := pay_bound (g := g) base e hx
      rw [ordinary_transfer hzero ij jk]
      exact (h₀.trans_eq (map_add (eval x) _ _)).trans (add_le_add_left basic _)

theorem bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.Scan b E) (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word) :
    ∀ i j k : Label, i < j → j < k →
      g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
        Q b g.word Y i j k + (if Strong.face g.q i j k then eval (triple g.word Y i j k)
          (E.poly g.q g.word i j k (split Y i j k)) else 0) :=
  fun i j k ij jk => comparison rows blank s f ij jk (g.scanned b E scan i j k ij jk)

#print axioms bound
end T22.Labelled.Seal.Marked
