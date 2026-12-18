import T22.RankWideGram
/-! A route points directly to a checked ascending source. All
coordinate permutations are explicit. There is no recursion through
certificate pointers. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Factory Fold Moment.MarkCharge CAP.Enum

variable (g : Marked) (M : Bank) (E : Extra) (routes : List ℕ)

def linkedPay (i j k a b c : Label) (x : Frame) :=
  a < b ∧ b < c ∧ pathKey routes a b c = 0 ∧
  Strong.face g.q i j k = false ∧ Strong.face g.q a b c = false ∧
  g.c_free M a b c = false ∧ g.orders ≤ 6 ∧ g.degree ≤ 5 ∧
  adjust M a b c = 0 ∧ adjust M i j k = 0 ∧ wzero M i j k = true ∧
  g.led.net i.val j.val k.val ≤ g.led.net a.val b.val c.val ∧
  g.GramPattern x.1 x.2.1 x.2.2 a b c

instance (i j k a b c : Label) (x : Frame) : Decidable (g.linkedPay M routes i j k a b c x) := by
  unfold linkedPay
  infer_instance

def transferRef (i j k : Label) :=
  let v := pathKey routes i j k
  let x := src v
  if v = 0 then g.mixed_pass M E i j k else
    decide (g.linkedPay M routes i j k x.1 x.2.1 x.2.2 (order i j k (v%8)))

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
variable (g : Marked) (b : Bank) (E : Extra) (R : List ℕ)

def tail_column (i j : ℕ) : Bool :=
  allBelow (fun k => !Nat.blt j k || g.transferRef b E R (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k)) 22

def tail_layer (i : ℕ) : Bool :=
  allBelow (fun j => !Nat.blt i j || g.tail_column b E R i j) 22

def tail_Scan := Rank.Scalar.span (fun i => g.tail_layer b E R i = true) 0 20

theorem tail_scanned (h : g.tail_Scan b E R) (i j k : Label)
    (ij : i < j) (jk : j < k) : g.transferRef b E R i j k = true := by
  have a : i.val < j.val := ij
  have c : j.val < k.val := jk
  have d : k.val < 22 := k.isLt
  have H := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have H' : g.tail_column b E R i j = true := by
    simpa only [Nat.blt_eq.mpr a,Bool.not_true,Bool.false_or] using
      (allBelow_iff _ _).mp H j.val j.isLt
  simpa only [Nat.blt_eq.mpr c,Bool.not_true,Bool.false_or,Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] using!
      (allBelow_iff _ _).mp H' k.val d

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
theorem tail_ok (g : Marked) (b : Bank) (E : Extra) (R : List ℕ) (i : ℕ) (hl : i < 20)
    (h : Rank.Scalar.span (fun j => g.tail_column b E R i j = true) (i+1) (20-i)) :
    g.tail_layer b E R i = true :=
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

variable {g Y} {b : Bank} {E : Extra} {r : List ℕ} {i j k : Label}
theorem transfer_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.tail_Scan b E r) (s : Moment.Marked.Setup Y g.q g.word)
    (ij : i < j) (jk : j < k) {a u c : Label} {n : ℕ}
    (l : g.linkedPay b r i j k a u c (order i j k n)) :
    g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
       Q b g.word Y i j k + g.contribution E Y i j k := by
  obtain ⟨ha,hc,hpath,ef,es,hf,ho,hd,hsrc,hDst,hw,fee,pattern⟩ := l
  have hp : g.mixed_pass b E a u c = true := by
    simpa only [transferRef,hpath,if_true] using! g.tail_scanned b E r scan a u c ha hc
  simp only [mixed_pass,es,Bool.false_eq_true,if_false,hf,Bool.false_or,Bool.and_eq_true] at hp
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
  obtain ⟨F,hp₀,hn⟩ := g.sharpened_eq blank rows f
  have nonneg := hn x hx (determinant_nonneg s.s.minimal.1 x _ _ _ hu hv hz)
  have bound := g.billed_bound (hp₀.plus (Packed.grab_ok g.slim (adjust b a u c))) hp.2 hx
  rw [map_add,eval3,hsrc,vertex_zero,add_zero,map_sub] at bound
  have hg := g.forms.eval_triplePoly Y x t.1 t.2.1 t.2.2 hu hv hz
  rw [g.gram_match_eq rows blank ho hd e f pattern] at hg
  have le : g.credit i j k ≤ g.credit a u c :=
    div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr fee) _) (by norm_num)
  rw [contribution,ef,if_neg Bool.false_ne_true,add_zero,ordinary_transfer hw ij jk,
    eval3,hDst,vertex_zero,add_zero,eq]
  exact le.trans ((bound.trans (sub_le_self _ nonneg)).trans_eq hg)

theorem tail_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.tail_Scan b E r) (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word) :
    ∀ i j k : Label, i < j → j < k →
      g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
        Q b g.word Y i j k + (if Strong.face g.q i j k then eval (triple g.word Y i j k)
          (E.poly g.q g.word i j k (split Y i j k)) else 0) := by
  intro i j k ij jk
  have h := g.tail_scanned b E r scan i j k ij jk
  unfold transferRef at h
  dsimp only at h
  split at h
  · exact mixed_comparison rows blank s f ij jk h
  · exact transfer_bound rows blank scan s ij jk (of_decide_eq_true h)

#print axioms tail_bound
end T22.Labelled.Seal.Marked
