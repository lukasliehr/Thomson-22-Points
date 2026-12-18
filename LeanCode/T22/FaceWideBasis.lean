import T22.FaceMarkedOdd

/-! A common lower bound per unsplit pair. Evaluate the expensive
rooted and zonal terms once, then check the difference between the
zero-loss charge and each conditional charge. On an inserted edge
the difference can itself be certified by two low-degree squares. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Band
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open Rank.Labels Moment.Marked Piece
open scoped RealInnerProductSpace

def budget (w : ℕ) (i j : Label) := CAP.slot 96 w (22*i.val+j.val)
def δ (w : ℕ) (i j : Label) := (budget w i j:ℝ) / 2^96
def reserve (w : ℕ) (i j : Label) := rat (budget w i j) (2^96)

theorem reserve_eq (w : ℕ) (i j : Label) :
    Models pairLayout (reserve w i j) (C (δ w i j)) :=
  (Models.rat _ _ (by norm_num : 0 < (2:ℕ)^96)).congr
    (by simp only [δ,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast])

def positive (n : ℕ) (x : Entry) :=
  Digits.check pairLayout n x && decide (0 ≤ Digits.score pairLayout.W n x.num)

theorem positive_sound {x : Entry} {u : Poly} {n : ℕ} {p : Vector3} (h : Models pairLayout x u)
    (ok : positive n x = true) (hp : Cube p) : 0 ≤ eval p u :=
  let ⟨t,e⟩ := Bool.and_eq_true_iff.mp ok
  have e₁ : (0:ℝ) ≤ Digits.score pairLayout.W n x.num := by exact_mod_cast of_decide_eq_true e
  nonneg_of_mul_nonneg_right (e₁.trans (Digits.bound h pairSound t hp)) (Nat.cast_pos.mpr h.1)

variable (b : Book) (a : Job) (w : ℕ)

def anchor (i j : Label) :=
  precise ((Two.bill b a i j 0).minus (reserve w i j))
    (arg (a.variableFor i j) a.g.word i j 0) (b.tailAt i j 0)

def item (i j : Label) (k : ℕ) :=
  (a.gates.pack i j k).plus (a.term i j k)

def amount (i j : Label) (k : ℕ) :=
  a.gates.fee i j k + a.termPoly i j k

theorem item_eq (i j : Label) (k : ℕ) :
    Models pairLayout (item a i j k) (amount a i j k) :=
  (a.gates.gate_eq i j k).plus (a.term_eq i j k)

def change (i j : Label) (k : ℕ) :=
  ((item a i j 0).plus (reserve w i j)).minus (item a i j k)

theorem change_eq (i j : Label) (k : ℕ) :
    Models pairLayout (change a w i j k) (amount a i j 0 + C (δ w i j) - amount a i j k) :=
  ((item_eq a i j 0).plus (reserve_eq w i j)).minus (item_eq a i j k)

def test (i j : Label) (k : ℕ) :=
  if k = 0 then true
  else if k = 3 ∧ edge a.g.q i j = true then
    positive 20 ((change a w i j k).minus
      (Two.packed (b.factorsAt i j k) (arg true a.g.word i j k)))
  else positive 6 (change a w i j k)

theorem test_sound {Y : Config} (s : Setup Y a.g.q a.g.word)
    {i j : Label} (h : i < j) (hp : test b a w i j (mode Y a.g.q i j) = true) :
    let x := coords a.g.word Y i j
    eval x (amount a i j (mode Y a.g.q i j)) ≤ eval x (amount a i j 0) + δ w i j := by
  have hx := cube s h
  have hm := change_eq a w i j (mode Y a.g.q i j)
  unfold test at hp
  split at hp
  · rename_i z
    rw [z]
    exact le_add_of_nonneg_right (by unfold δ;positivity)
  split at hp
  · rename_i ins
    have hy := bounded s h true (fun _ => ins.2)
    have hn := Two.nonneg (b.factorsAt i j (mode Y a.g.q i j)) hy
    have he := positive_sound (hm.minus (Two.packed_eq _ (arg_eq _ _ _ _ _))) hp hx
    rw [map_sub,map_sub,map_add,eval_C] at he
    exact sub_nonneg.mp (hn.trans (sub_nonneg.mp he))
  · have he := positive_sound hm hp hx
    rw [map_sub,map_add,eval_C] at he
    exact sub_nonneg.mp he

theorem anchor_sound (ok : validStore a.g.rows = true) (hb : a.g.empty = true)
    {Y : Config} (s : Setup Y a.g.q a.g.word) {i j : Label} (h : i < j)
    (a0 : a.variableFor i j = false)
    (ha : anchor b a w i j = true) (ht : test b a w i j (mode Y a.g.q i j) = true) :
    b.Valid a Y i j := by
  have hx := cube s h
  have harg : |eval (coords a.g.word Y i j) (expr (a.variableFor i j) a.g.word i j 0)| ≤ 1 := by
    simp only [expr,a0,Bool.false_eq_true,if_false,eval_X]
    exact hx 0
  have H := precise_lower ((Two.bill_eq b a ok hb h 0).minus (reserve_eq w i j))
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

end T22.Labelled.Seal.Marked.Band
