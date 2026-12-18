import T22.FaceWideScan

/-! A zero residual pointer requests a direct monomial comparison on
the full axis. Narrow charts can use the more precise comparison in
their own Chebyshev basis. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Band
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open Rank.Labels Moment.Marked Piece
open scoped RealInnerProductSpace

namespace Tight
open CAP.Enum
variable (b : Book) (a : Job) (w : ℕ)

def accept (p x : Entry) (u : ℕ) :=
  if Nat.beq u 0 then positive 20 p else precise p x u

theorem verified {p x : Entry} {r s : Poly} {v : Vector3} {u : ℕ}
    (h : Models pairLayout p r) (q : Models pairLayout x s)
    (ht : accept p x u = true) (hy : Cube v) (hx : |eval v s| ≤ 1) :
    0 ≤ eval v r := by
  unfold accept at ht
  split at ht
  · exact positive_sound h ht hy
  exact precise_lower h q ht hy hx

def main (i j : Label) :=
  accept ((Two.bill b a i j 0).minus (reserve w i j))
    (arg (a.variableFor i j) a.g.word i j 0) (b.tailAt i j 0)

def chart (i j : Label) (k : ℕ) :=
  accept (Two.bill b a i j k)
    (arg (a.variableFor i j) a.g.word i j k) (b.tailAt i j k)

theorem main_sound (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word) {i j : Label} (h : i < j)
    (a0 : a.variableFor i j = false)
    (ha : main b a w i j = true) (ht : test b a w i j (mode Y a.g.q i j) = true) :
    b.Valid a Y i j := by
  have hx := cube s h
  have harg : |eval (coords a.g.word Y i j) (expr (a.variableFor i j) a.g.word i j 0)| ≤ 1 := by
    simp only [expr,a0,Bool.false_eq_true,if_false,eval_X]
    exact hx 0
  have H := verified ((Two.bill_eq b a ok hb h 0).minus (reserve_eq w i j))
    (arg_eq _ _ _ _ _) ha hx harg
  have N := Two.nonneg (b.factorsAt i j 0) harg
  have C := test_sound b a w s h ht
  have hy := s.s.minimal.1
  have hd : 0 < ‖Y i - Y j‖ := norm_sub_pos_iff.mpr (hy.1.ne h.ne)
  have upper := Minor.quote_bound a.g.word i j hx hd
    (by rw [point_value];exact chord_sq hy i j)
  have he := point_value a.g.word Y i j
  simp only [amount,map_add,a.term_value s h] at C
  simp only [Job.corePoly,map_sub,eval_C,a.g.forms.eval_pairPoly Zero hy _ i j he] at H
  unfold Book.Valid Book.gate
  linarith only [H,C,N,upper]



theorem chart_sound (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word) {i j : Label} (h : i < j)
    (hp : chart b a i j (mode Y a.g.q i j) = true) :
    b.Valid a Y i j := by
  have hx := cube s h
  have hz := bounded s h (a.variableFor i j) (fun e => (Bool.and_eq_true_iff.mp e).2)
  have ht := verified (Two.bill_eq b a ok hb h _) (arg_eq _ _ _ _ _) hp hx hz
  have hn := Two.nonneg (b.factorsAt i j (mode Y a.g.q i j)) hz
  have hy := s.s.minimal.1
  have hd : 0 < ‖Y i - Y j‖ := norm_sub_pos_iff.mpr (hy.1.ne h.ne)
  have upper := Minor.quote_bound a.g.word i j hx hd
    (by rw [point_value];exact chord_sq hy i j)
  have he := point_value a.g.word Y i j
  simp only [Job.corePoly,map_sub,eval_C,a.g.forms.eval_pairPoly Zero hy _ i j he,
    a.term_value s h] at ht
  unfold Book.Valid Book.gate
  linarith only [ht,hn,upper]

def bundle (q w : ℕ) (i j : Label) (f : ℕ → Bool) :=
  (!offered q w i j || f 3) && allBelow f (cap q w i j + 1)

theorem hit {Y : Config} {q w : ℕ} (s : Setup Y q w)
    {i j : Label} {f : ℕ → Bool} (h : bundle q w i j f = true) :
    f (mode Y q i j) = true := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  unfold mode
  split
  · rename_i hz
    rw [included s hz,Bool.not_true,Bool.false_or] at u
    exact u
  exact (allBelow_iff _ _).mp v _ (Nat.lt_succ_of_le (cap_bound s i j))

def live (i j : Label) :=
  if a.variableFor i j then bundle a.g.q a.g.word i j (chart b a i j)
  else main b a w i j && bundle a.g.q a.g.word i j (test b a w i j)

def layer (i : ℕ) :=
  allBelow (fun j => !Nat.blt i j || live b a w (vertex i) (vertex j)) 22

def Scan := Rank.Scalar.span (fun i => layer b a w i = true) 0 21

theorem active (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word) {i j : Label} (h : i < j)
    (e : live b a w i j = true) : b.Valid a Y i j := by
  unfold live at e
  split at e
  · exact chart_sound b a ok hb s h (hit s e)
  · rename_i z
    obtain ⟨ha,hk⟩ := Bool.and_eq_true_iff.mp e
    exact main_sound b a w ok hb s h (Bool.eq_false_iff.mpr z) ha (hit s hk)

theorem scanned {Y : Config} (s : Setup Y a.g.q a.g.word)
    (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    (h : Scan b a w) (i j : Label) (ij : i < j) : b.Valid a Y i j :=
  have lt : i.val < j.val := ij
  have hi := Rank.Scalar.span.get (i:=i.val) h (Nat.zero_le _) (by omega)
  have act : live b a w i j = true := by
    have e (v : Label) : vertex v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simpa only [Nat.blt_eq.mpr lt,Bool.not_true,Bool.false_or,e] using
      (allBelow_iff _ _).mp hi j.val j.isLt
  active b a w ok hb s ij act

end Tight
end T22.Labelled.Seal.Marked.Band
