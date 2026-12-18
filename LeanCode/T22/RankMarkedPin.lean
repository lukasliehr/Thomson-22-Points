import T22.RankMarkedCompactBridge
import T22.FaceMarked78

/-! A prescribed set of weak edges fixes the face value.
Only the actual split is required in this case. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open CAP.ThreePoint Unordered Moment.MarkCharge Rank.Labels
open scoped RealInnerProductSpace
open CAP.Enum
set_option maxHeartbeats 2000000

def inside (q w : ℕ) (i j k : Label) : Option (Fin 3) :=
  if Piece.offered q w i j then some 0 else if Piece.offered q w i k then some 1
  else if Piece.offered q w j k then some 2 else none

def pin (g : Marked) (b : Bank) (E : Extra) (i j k : Label) : Bool :=
  if Strong.face g.q i j k then g.c_tested b E i j k (inside g.q g.word i j k)
  else g.c_pass b E i j k

theorem inside_correct {q w : ℕ} {i j k : Label} {Y : Config}
    (s : Moment.Marked.Setup Y q w) (known : Piece.Exact Y q w) (face : Strong.face q i j k = true) :
    inside q w i j k = split Y i j k := by
  have iff' (u v : Label) (e : edge q u v = true) :
      Piece.offered q w u v = true ↔ ⟪Y u,Y v⟫ < 0.475 :=
    ⟨fun h => (Price.inserted.mp (known u v h)).2,
     fun h => Piece.included s (Price.inserted.mpr ⟨e,h⟩)⟩
  simp only [Strong.face,Bool.and_eq_true] at face
  simp only [inside,split,iff' i j face.1.1,iff' i k face.1.2,iff' j k face.2]

variable (g : Marked) (b : Bank) (E : Extra)

def pin_column (i j : ℕ) : Bool :=
  allBelow (fun k => !Nat.blt j k || g.pin b E (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k)) 22

def pin_layer (i : ℕ) : Bool :=
  allBelow (fun j => !Nat.blt i j || g.pin_column b E i j) 22

def pin_Scan := Rank.Scalar.span (fun i => g.pin_layer b E i = true) 0 20

theorem pin_scanned (h : g.pin_Scan b E) (i j k : Label)
    (ij : i < j) (jk : j < k) : g.pin b E i j k = true := by
  have a : i.val < j.val := ij
  have c : j.val < k.val := jk
  have d : k.val < 22 := k.isLt
  have H := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have H' : g.pin_column b E i j = true := by
    simpa only [Nat.blt_eq.mpr a,Bool.not_true,Bool.false_or] using
      (allBelow_iff _ _).mp H j.val j.isLt
  simpa only [Nat.blt_eq.mpr c,Bool.not_true,Bool.false_or,Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] using!
      (allBelow_iff _ _).mp H' k.val d

theorem pin_ok (g : Marked) (b : Bank) (E : Extra) (i : ℕ) (hl : i < 20)
    (h : Rank.Scalar.span (fun j => g.pin_column b E i j = true) (i+1) (20-i)) :
    g.pin_layer b E i = true :=
  (allBelow_iff _ _).mpr fun j hj => by
    by_cases ht : i < j
    · apply Bool.or_eq_true_iff.mpr
      right
      by_cases hu : j < 21
      · exact Rank.Scalar.span.get h ht (by omega)
      · exact (allBelow_iff _ _).mpr fun k hk => by simp [show Nat.blt j k = false from
          Bool.eq_false_iff.mpr (fun e => (Nat.not_lt.mpr (by omega : k ≤ j)) (Nat.blt_eq.mp e))]
    · simp [Bool.eq_false_iff.mpr (show ¬ Nat.blt i j = true from mt Nat.blt_eq.mp ht)]

variable {g : Marked} {b : Bank} {E : Extra} {Y : Config} {i j k : Label}
theorem pin_comparison (rows : validStore g.rows = true) (blank : g.empty = true)
    (s : Moment.Marked.Setup Y g.q g.word) (known : Piece.Exact Y g.q g.word) (f : Forced Y g.q g.word)
    (ij : i < j) (jk : j < k) (h : g.pin b E i j k = true) :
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
  obtain ⟨F,hf,hn⟩ := g.c_triangle_eq blank rows d
  have nonneg := hn x hx (determinant_nonneg s.s.minimal.1 x i j k hu hv hw)
  have base := hf.plus (pack3_eq g.slim (adjust b i j k))
  have basic := ((map_sub (eval x) _ _).trans_le (sub_le_self _ nonneg)).trans_eq
    (g.forms.eval_triplePoly Y x i j k hu hv hw)
  by_cases face : Strong.face g.q i j k = true
  · let p := split Y i j k
    have ht : g.c_tested b E i j k p = true := by
      simpa only [pin,if_pos face,inside_correct s known face,p] using! h
    have hp := allowed_actual s f ij jk face
    rw [c_tested,show allowed g.word i j k p = true from hp,Bool.not_true,Bool.false_or] at ht
    obtain ⟨H,hm,hpos⟩ := c_plane s.s face x hu hv hw
    have hm' := (((base.minus hm).plus (c_weak_model g b i j k p)).plus
      (E.models g.slim g.q g.word i j k p))
    have h₀ := c_pay_bound (g := g) hm' ht hx
    rw [map_add,map_add,map_sub,map_add] at h₀
    rw [contribution,if_pos face,split_transfer (g := g) b _ s.s face ij jk]
    unfold credit Ledger.rawTriple
    rw [← add_assoc (tri (g.forms.roots Y) (g.forms.shares Y) i j k)]
    exact h₀.trans (add_le_add_left (add_le_add_left
      ((sub_le_self _ hpos).trans (add_le_add_left basic _)) _) _)
  · rw [contribution,if_neg face,add_zero]
    rw [pin,if_neg face,c_pass,if_neg face] at h
    obtain ⟨hzero,h'⟩ := Bool.and_eq_true_iff.mp h
    rcases Bool.or_eq_true_iff.mp h' with e|e
    · exact free_bound blank hzero (g.free_ok b e) ij jk Y
    · have h₀ := c_pay_bound (g := g) base e hx
      rw [ordinary_transfer hzero ij jk]
      exact (h₀.trans_eq (map_add (eval x) _ _)).trans (add_le_add_left basic _)

theorem pin_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.pin_Scan b E) (s : Moment.Marked.Setup Y g.q g.word) (known : Piece.Exact Y g.q g.word) (f : Forced Y g.q g.word) :
    ∀ i j k : Label, i < j → j < k →
      g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
        Q b g.word Y i j k + (if Strong.face g.q i j k then eval (triple g.word Y i j k)
          (E.poly g.q g.word i j k (split Y i j k)) else 0) :=
  fun i j k ij jk => pin_comparison rows blank s known f ij jk (g.pin_scanned b E scan i j k ij jk)

#print axioms pin_bound
end T22.Labelled.Seal.Marked
