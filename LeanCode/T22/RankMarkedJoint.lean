import T22.RankMarkedSwift
import T22.RankMarkedCollect
import T22.LocalRimFast

/-! Reuse the exact angular templates and the compact integer
quadratic forms encoded by the checked rim table. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open CAP.ThreePoint Unordered Moment.MarkCharge
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
variable (g : Marked) (b : Bank) (E : Extra)

def joint_first (i j k : Label) :=
  (g.directDiff i j k).plus (pack3 g.slim (adjust b i j k))

def joint_tested (i j k : Label) (p : Option (Fin 3)) : Bool :=
  !allowed g.word i j k p ||
  g.c_pay ((((g.joint_first b i j k).minus (g.c_bent i j k)).plus
      (g.c_weakTerm b i j k p)).plus (E.fastPack g.slim g i j k p))
    (g.led.net i.val j.val k.val)

def joint_pass (i j k : Label) : Bool :=
  if Strong.face g.q i j k then
    g.joint_tested b E i j k none &&
     (g.joint_tested b E i j k (some 0) &&
      (g.joint_tested b E i j k (some 1) && g.joint_tested b E i j k (some 2)))
  else wzero b i j k && (g.c_free b i j k ||
    g.c_pay (g.joint_first b i j k) (g.led.net i.val j.val k.val))

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
variable (g : Marked) (b : Bank) (E : Extra)

def joint_column (i j : ℕ) : Bool :=
  allBelow (fun k => !Nat.blt j k || g.joint_pass b E (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k)) 22

def joint_layer (i : ℕ) : Bool :=
  allBelow (fun j => !Nat.blt i j || g.joint_column b E i j) 22

def joint_Scan := Rank.Scalar.span (fun i => g.joint_layer b E i = true) 0 20

theorem joint_scanned (h : g.joint_Scan b E) (i j k : Label)
    (ij : i < j) (jk : j < k) : g.joint_pass b E i j k = true := by
  have a : i.val < j.val := ij
  have c : j.val < k.val := jk
  have d : k.val < 22 := k.isLt
  have H := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have H' : g.joint_column b E i j = true := by
    simpa only [Nat.blt_eq.mpr a,Bool.not_true,Bool.false_or] using
      (allBelow_iff _ _).mp H j.val j.isLt
  simpa only [Nat.blt_eq.mpr c,Bool.not_true,Bool.false_or,Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] using!
      (allBelow_iff _ _).mp H' k.val d

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
theorem joint_ok (g : Marked) (b : Bank) (E : Extra) (i : ℕ) (hl : i < 20)
    (h : Rank.Scalar.span (fun j => g.joint_column b E i j = true) (i+1) (20-i)) :
    g.joint_layer b E i = true :=
  (allBelow_iff _ _).mpr fun j hj => by
    by_cases ht : i < j
    · apply Bool.or_eq_true_iff.mpr
      right
      by_cases hu : j < 21
      · exact Rank.Scalar.span.get h ht (by omega)
      · exact (allBelow_iff _ _).mpr fun k hk => by simp [show Nat.blt j k = false from
          Bool.eq_false_iff.mpr (fun e => (Nat.not_lt.mpr (by omega : k ≤ j)) (Nat.blt_eq.mp e))]
    · simp [Bool.eq_false_iff.mpr (show ¬ Nat.blt i j = true from mt Nat.blt_eq.mp ht)]
end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open CAP.ThreePoint Unordered Moment.MarkCharge
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

variable {g : Marked} {b : Bank} {E : Extra} {Y : Config} {i j k : Label}

theorem joint_all_splits (h : g.joint_pass b E i j k = true) (hf : Strong.face g.q i j k = true) :
    ∀ p, g.joint_tested b E i j k p = true := by
  simp only [joint_pass,if_pos hf,Bool.and_eq_true] at h
  intro p
  cases p with
  | none => exact h.1
  | some p =>
    fin_cases p
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem joint_comparison (rows : validStore g.rows = true) (blank : g.empty = true)
    (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word)
    (ij : i < j) (jk : j < k) (h : g.joint_pass b E i j k = true) :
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
  obtain ⟨F,hf,hn⟩ := g.direct_eq blank rows d
  have nonneg := hn x hx (determinant_nonneg s.s.minimal.1 x i j k hu hv hw)
  have base := hf.plus (pack3_eq g.slim (adjust b i j k))
  have basic := ((map_sub (eval x) _ _).trans_le (sub_le_self _ nonneg)).trans_eq
    (g.forms.eval_triplePoly Y x i j k hu hv hw)
  by_cases face : Strong.face g.q i j k = true
  · let p := split Y i j k
    have ht := joint_all_splits h face p
    have hp := allowed_actual s f ij jk face
    rw [joint_tested,show allowed g.word i j k p = true from hp,Bool.not_true,Bool.false_or] at ht
    obtain ⟨H,hm,hpos⟩ := c_plane s.s face x hu hv hw
    have hm' := (((base.minus hm).plus (c_weak_model g b i j k p)).plus
      (E.fastModels g.slim g i j k p))
    have h₀ := c_pay_bound (g := g) hm' ht hx
    rw [map_add,map_add,map_sub,map_add] at h₀
    rw [contribution,if_pos face,split_transfer (g := g) b _ s.s face ij jk]
    unfold credit Ledger.rawTriple
    rw [← add_assoc (tri (g.forms.roots Y) (g.forms.shares Y) i j k)]
    exact h₀.trans (add_le_add_left (add_le_add_left
      ((sub_le_self _ hpos).trans (add_le_add_left basic _)) _) _)
  · rw [contribution,if_neg face,add_zero]
    rw [joint_pass,if_neg face] at h
    obtain ⟨hzero,h'⟩ := Bool.and_eq_true_iff.mp h
    rcases Bool.or_eq_true_iff.mp h' with e|e
    · exact free_bound blank hzero (g.free_ok b e) ij jk Y
    · have h₀ := c_pay_bound (g := g) base e hx
      rw [ordinary_transfer hzero ij jk]
      exact (h₀.trans_eq (map_add (eval x) _ _)).trans (add_le_add_left basic _)

theorem joint_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.joint_Scan b E) (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word) :
    ∀ i j k : Label, i < j → j < k →
      g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
        Q b g.word Y i j k + (if Strong.face g.q i j k then eval (triple g.word Y i j k)
          (E.poly g.q g.word i j k (split Y i j k)) else 0) :=
  fun i j k ij jk => joint_comparison rows blank s f ij jk (g.joint_scanned b E scan i j k ij jk)

#print axioms joint_bound
end T22.Labelled.Seal.Marked
