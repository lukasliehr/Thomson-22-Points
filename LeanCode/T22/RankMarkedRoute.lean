import T22.RankMarkedLink

/-! A transferred lower bound uses the representative on the target's
three inner products. The actual star and weak corrections vanish on
both nonface terms. No permutation of the other vertices is assumed. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset Fold
open CAP.ThreePoint Unordered Moment.MarkCharge
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

variable (g : Marked) (Y : Config)

theorem exchange (i j k : Label) : g.forms.shares Y i j k = g.forms.shares Y j i k :=
  have e : g.share i j k = g.share j i k := by
    simp only [share,norm,shareWord,segment_swap g.word i j,min_comm i j,max_comm i j,
      eq_comm (a := i) (b := j)]
  congrArg₂ (fun p : Uni => fun x => Polynomial.eval x p) e (real_inner_comm _ _)

theorem left_swap (i j k : Label) :
    tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) j i k := by
  rw [tri,tri,g.exchange Y i j k,root_swap g.forms Y k i j]; ring

theorem right_swap (i j k : Label) :
    tri (g.forms.roots Y) (g.forms.shares Y) i j k =
      tri (g.forms.roots Y) (g.forms.shares Y) i k j := by
  rw [tri,tri,g.exchange Y j k i,root_swap g.forms Y i j k]; ring

theorem reorder {i j k : Label} (d : Distinct3 i j k) : ∀ n : ℕ,
    let t := order i j k n
    Distinct3 t.1 t.2.1 t.2.2 ∧
      tri (g.forms.roots Y) (g.forms.shares Y) i j k =
        tri (g.forms.roots Y) (g.forms.shares Y) t.1 t.2.1 t.2.2
  | 0 => ⟨d,rfl⟩
  | 1 => ⟨⟨d.2.1,d.1,d.2.2.symm⟩,g.right_swap Y i j k⟩
  | 2 => ⟨⟨d.1.symm,d.2.2,d.2.1⟩,g.left_swap Y i j k⟩
  | 3 => ⟨⟨d.2.2,d.1.symm,d.2.1.symm⟩,(g.left_swap Y i j k).trans (g.right_swap Y j i k)⟩
  | 4 => ⟨⟨d.2.1.symm,d.2.2.symm,d.1⟩,(g.right_swap Y i j k).trans (g.left_swap Y i k j)⟩
  | _+5 => ⟨⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩,(g.left_swap Y i j k).trans
      ((g.right_swap Y j i k).trans (g.left_swap Y j k i))⟩

variable {g Y} {b : Bank} {E : Extra} {r : List ℕ} {i j k : Label}
theorem located (s : Moment.Marked.Setup Y g.q g.word) {x y : Label} (h : x ≠ y) :
    ⟪Y x,Y y⟫ ∈ Set.Icc (segment g.word x y).lo (segment g.word x y).hi :=
  (lt_or_gt_of_ne h).elim (s.domain x y) fun he => by
    rw [segment_swap,real_inner_comm]
    exact s.domain y x he

theorem reuse_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.ref_Scan b E r) (s : Moment.Marked.Setup Y g.q g.word)
    (ij : i < j) (jk : j < k) {a u c : Label} {n : ℕ}
    (l : g.linked b r i j k a u c (order i j k n)) :
    g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
       Q b g.word Y i j k + g.contribution E Y i j k := by
  obtain ⟨ha,hc,hpath,ef,es,hf,ho,hd,hsrc,hDst,hw,fee,pattern⟩ := l
  have hp : g.batch_pass b E a u c = true := by
    simpa only [reference,hpath,if_true] using! g.ref_scanned b E r scan a u c ha hc
  simp only [batch_pass,es,Bool.false_eq_true,if_false,hf,Bool.false_or,Bool.and_eq_true] at hp
  have d : Distinct3 i j k := ⟨ij.ne,(ij.trans jk).ne,jk.ne⟩
  have f : Distinct3 a u c := ⟨ha.ne,(ha.trans hc).ne,hc.ne⟩
  let t := order i j k n
  let x := triple g.word Y t.1 t.2.1 t.2.2
  obtain ⟨e,eq⟩ := g.reorder Y d n
  have hx : Cube x := fun v => by
    fin_cases v
    · exact (segment g.word _ _).cube (located s e.1)
    · exact (segment g.word _ _).cube (located s e.2.1)
    · exact (segment g.word _ _).cube (located s e.2.2)
  have hu : eval x ((segment g.word a u).affine 0) = ⟪Y t.1,Y t.2.1⟫ := by
    rw [← same_segment pattern.1]; exact (segment g.word _ _).eval_affine rfl
  have hv : eval x ((segment g.word a c).affine 1) = ⟪Y t.1,Y t.2.2⟫ := by
    rw [← same_segment pattern.2.1]; exact (segment g.word _ _).eval_affine rfl
  have hz : eval x ((segment g.word u c).affine 2) = ⟪Y t.2.1,Y t.2.2⟫ := by
    rw [← same_segment pattern.2.2.1]; exact (segment g.word _ _).eval_affine rfl
  obtain ⟨F,hp₀,hn⟩ := g.tagged_eq blank rows f
  have nonneg := hn x hx (determinant_nonneg s.s.minimal.1 x _ _ _ hu hv hz)
  have bound := g.billed_bound (hp₀.plus (Packed.grab_ok g.slim (adjust b a u c))) hp.2 hx
  rw [map_add,eval3,hsrc,vertex_zero,add_zero,map_sub] at bound
  have hg := g.forms.eval_triplePoly Y x t.1 t.2.1 t.2.2 hu hv hz
  rw [g.match_eq blank ho hd e f pattern] at hg
  have le : g.credit i j k ≤ g.credit a u c :=
    div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr fee) _) (by norm_num)
  rw [contribution,ef,if_neg Bool.false_ne_true,add_zero,ordinary_transfer hw ij jk,
    eval3,hDst,vertex_zero,add_zero,eq]
  exact le.trans ((bound.trans (sub_le_self _ nonneg)).trans_eq hg)

theorem ref_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.ref_Scan b E r) (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word) :
    ∀ i j k : Label, i < j → j < k →
      g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
        Q b g.word Y i j k + (if Strong.face g.q i j k then eval (triple g.word Y i j k)
          (E.poly g.q g.word i j k (split Y i j k)) else 0) := by
  intro i j k ij jk
  have h := g.ref_scanned b E r scan i j k ij jk
  unfold reference at h
  dsimp only at h
  split at h
  · exact batch_comparison rows blank s f ij jk h
  · exact reuse_bound rows blank scan s ij jk (of_decide_eq_true h)

#print axioms ref_bound
end T22.Labelled.Seal.Marked
