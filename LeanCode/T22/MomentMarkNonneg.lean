import T22.MomentMarkAdj

/-! Nonnegativity of each sum of positive matrices. A weak insertion
uses the four distinct signed cofactor sums and both hinge inequalities. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six QuadCharge
open scoped RealInnerProductSpace

def UnitAt (x : Vector6) (a : Entry) := ∃ t : ℝ, Value x a t ∧ |t| ≤ 1

structure Edges (x : Vector6) (A : Quad) (a : ℕ) (b : Branch) : Prop where
  cube : Cube x
  rep : Represents x (gram a) A
  minor : NN x (side (gram a))
  norm : ∀ j, UnitAt x (localAxis a b j)
  signed : b = .weak → ∀ i, 0 ≤ Rim.signed (A 0) (A 1) (A 2) (A 3) i
  rim : b = .weak → NN x (rimWeight (gram a))
  opposite : b = .weak → NN x (oppositeWeight (gram a))

variable {x : Vector6} {A : Quad} {a : ℕ} {b : Branch}

theorem natural (n : ℕ) : NN x (Entry.integer n) :=
  ⟨_,Models.integer n, (Nat.cast_nonneg _).trans_eq (map_natCast _ n).symm⟩

theorem square_nn (d n : ℕ) (hd : d ≤ 2) (c : ℕ → ℕ) :
    NN x (square d 48 0 n c) :=
  let ⟨p,hp,he⟩ := square_correct d 48 0 n c hd (by decide) (by decide)
  ⟨p,hp,he x⟩

theorem near_nn (h : Edges x A a b) (j : Fin 6) : NN x (near a b j) :=
  let ⟨u,hu,hb⟩ := h.norm j
  (Value.one.minus (hu.power 2)).nn
    (sub_nonneg.mpr ((sq_abs u).symm.trans_le (pow_le_one₀ (abs_nonneg _) hb)))

theorem tip_nn (h : Edges x A a b) (i : Fin 12) : NN x (tip a b i) := by
  obtain ⟨u,hu,ha⟩ := h.norm (Fin.ofNat 6 (i.val/2))
  unfold tip
  split
  · exact (Value.one.minus hu).nn (sub_nonneg.mpr (abs_le.mp ha).2)
  · exact (Value.one.plus hu).nn (by linarith only [(abs_le.mp ha).1])

theorem circles_nn (h : Edges x A a b) (p : Certificate) : NN x (circles a b p) := by
  unfold circles
  apply NN.plus
  · apply NN.plus
    · exact (square_nn 2 28 (by decide) _).plus
        (NN.sumF fun j => (near_nn h j).times (square_nn 1 7 (by decide) _))
    · exact (natural _).times h.minor
  · apply NN.plus
    · exact cmpdTri_correct (X:=A) h.rep 48 0 (by decide) (by decide) _
    · exact NN.sumF fun i => (tip_nn h i).times
        (positionTri_correct (X:=A) h.rep 48 0 (by decide) (by decide) _)

theorem weak_nn (h : Edges x A a .weak) (p : Certificate) : NN x (weakExtras a p) := by
  apply NN.plus
  · exact NN.sumF fun i => ((signedRow_eq h.rep i).nn (h.signed rfl i)).times
      (NN.sumF fun j => (natural _).times (tip_nn h j))
  · exact ((h.rim rfl).times (square_nn 1 7 (by decide) _)).plus
      ((h.opposite rfl).times (square_nn 1 7 (by decide) _))

theorem charged_nn (h : Edges x A a b) (p : Certificate) : NN x (charge a b p) := by
  unfold charge
  apply NN.times
  · exact (Value.rat _ _ (by positivity)).nn (by positivity)
  · unfold innerCharge
    split
    · subst b
      exact (circles_nn h p).plus (weak_nn h p)
    · exact circles_nn h p

theorem tri_eq (t : ℕ) (i j k : Fin 6) :
    Value x (triCode t i j k) (val3 t (x i) (x j) (x k)) := by
  unfold triCode val3
  apply Value.total
  intro n
  have h := Value.rat (x:=x) (Labelled.Factory.signed 64 t n) (2^48) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact ((h.times ((Value.var i).power _)).times
    ((Value.var j).power _)).times ((Value.var k).power _)

def basicValue (x : Vector6) (t : Terms) :=
  (val3 t.a (x 0) (x 1) (x 3) + val3 t.b (x 0) (x 2) (x 4)) +
  (val3 t.c (x 1) (x 2) (x 5) + val3 t.d (x 3) (x 4) (x 5))

def weakValue (x : Vector6) (f : Part4) :=
  val3 f.left (x 0) (x 1) (x 3) + val3 f.right (x 0) (x 2) (x 4)

def result (x : Vector6) (f : Part4) (b : Branch) :=
  if f.kind = .split ∧ b = .weak then basicValue x f.terms + weakValue x f
  else basicValue x f.terms

theorem terms_eq (f : Part4) : Value x (termsAt f b) (result x f b) := by
  have ht (t : Terms) : Value x (base t) (basicValue x t) :=
    ((tri_eq t.a 0 1 3).plus (tri_eq t.b 0 2 4)).plus
      ((tri_eq t.c 1 2 5).plus (tri_eq t.d 3 4 5))
  unfold result termsAt
  split
  · exact (ht _).plus ((tri_eq f.left 0 1 3).plus (tri_eq f.right 0 2 4))
  · exact ht _

theorem approve_bound {e : Entry} {t : ℝ} {u : ℕ}
    (hv : Value x e t) (ha : approve u e = true) (hx : Cube x) :
    -(u:ℝ)/2^52 ≤ t := by
  have ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp ha
  have hs' : -(u:ℝ)*e.den ≤ 2^52 * (Digits.score params.W params.slots e.num : ℝ) := by
    exact_mod_cast of_decide_eq_true hs
  obtain ⟨p,hp,rfl⟩ := hv
  have h := Digits.bound hp Six.sound hd hx
  have hn : 0 < (e.den:ℝ) := Nat.cast_pos.mpr hp.1
  exact le_of_mul_le_mul_left (by linarith only [h,hs']) hn

theorem pass_bound {f : Part4} (h : Edges x A f.tags b) (ok : Passed f b) :
    result x f b ≤ f.units / 2^52 := by
  obtain ⟨p,hp⟩ := ok
  obtain ⟨g,hg,he⟩ := charged_nn h p
  have hv : Value x (charge f.tags b p) (MvPolynomial.eval x g) := ⟨g,hg,rfl⟩
  have v := ((Value.rat p.rank (2^52) (by decide)).times (det_zero h.rep)).minus hv
  have hh := approve_bound (v.minus (terms_eq f)) hp h.cube
  rw [mul_zero,zero_sub] at hh
  linarith only [he,hh]

end T22.Moment.MarkCharge
