import T22.RefSixSquares
import T22.MomentGram
import T22.MomentMinor
import T22.MomentAdjust

/-! Pointwise denotation of the six-variable packed arithmetic. We retain
the degree and mass bounds throughout, including during rank elimination. -/
noncomputable section
namespace T22.Moment.QuadCharge
open T22.Six MvPolynomial
open scoped RealInnerProductSpace

def Value (x : Vector6) (a : Entry) (u : ℝ) : Prop :=
  ∃ p : Poly, Models params a p ∧ eval x p = u

variable {x : Vector6} {a b : Entry} {u v : ℝ}

namespace Value
theorem congr (h : Value x a u) (e : u = v) : Value x a v := e ▸ h
theorem rat (n : ℤ) (d : ℕ) (hd : 0 < d) :
    Value x (Entry.rat n d) ((n:ℝ)/d) := ⟨_,Models.rat n d hd,eval_C _⟩
theorem one : Value x (Entry.integer 1) 1 := ⟨_,Models.one,map_one _⟩
theorem var (i : Fin 6) : Value x (Entry.variableAt params i) (x i) :=
  ⟨_,Models.variableAt i,eval_X _⟩
theorem plus (h : Value x a u) (g : Value x b v) : Value x (a.plus b) (u+v) :=
  let ⟨_,hp,he⟩ := h
  let ⟨_,hq,hf⟩ := g
  ⟨_,hp.plus hq, by rw [map_add,he,hf]⟩
theorem minus (h : Value x a u) (g : Value x b v) : Value x (a.minus b) (u-v) :=
  let ⟨_,hp,he⟩ := h
  let ⟨_,hq,hf⟩ := g
  ⟨_,hp.minus hq, by rw [map_sub,he,hf]⟩
theorem neg (h : Value x a u) : Value x a.neg (-u) :=
  let ⟨_,hp,he⟩ := h
  ⟨_,hp.neg, by rw [map_neg,he]⟩
theorem times (h : Value x a u) (g : Value x b v) : Value x (a.times b) (u*v) :=
  let ⟨_,hp,he⟩ := h
  let ⟨_,hq,hf⟩ := g
  ⟨_,hp.times hq, by rw [map_mul,he,hf]⟩
theorem power (h : Value x a u) (n : ℕ) : Value x (a.power n) (u^n) :=
  let ⟨_,hp,he⟩ := h
  ⟨_,hp.power n, by rw [map_pow,he]⟩
theorem total {n : ℕ} {e : ℕ → Entry} {f : ℕ → ℝ} (h : ∀ i, Value x (e i) (f i)) :
    Value x (Entry.total e n) (∑ i ∈ Finset.range n, f i) := by
  unfold Value at h
  choose w hw h' using h
  exact ⟨_,Models.total n (fun i _ => hw i), by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => h' i⟩
theorem sumF {n : ℕ} [NeZero n] {e : Fin n → Entry} {f : Fin n → ℝ}
    (h : ∀ i, Value x (e i) (f i)) : Value x (Entry.sumF e) (∑ i, f i) := by
  unfold Value at h
  choose w hw h' using h
  exact ⟨_,Models.sumF hw, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => h' i⟩
end Value

def NN (x : Vector6) (a : Entry) : Prop := ∃ p : Poly, Models params a p ∧ 0 ≤ eval x p

theorem Value.nn (h : Value x a u) (hu : 0 ≤ u) : NN x a :=
  let ⟨p,hp,e⟩ := h
  ⟨p,hp,hu.trans_eq e.symm⟩

namespace NN
theorem plus (h : NN x a) (g : NN x b) : NN x (a.plus b) :=
  let ⟨_,hp,he⟩ := h
  let ⟨_,hq,hf⟩ := g
  ⟨_,hp.plus hq,(add_nonneg he hf).trans_eq (map_add _ _ _).symm⟩

theorem times (h : NN x a) (g : NN x b) : NN x (a.times b) :=
  let ⟨_,hp,he⟩ := h
  let ⟨_,hq,hf⟩ := g
  ⟨_,hp.times hq,(mul_nonneg he hf).trans_eq (map_mul _ _ _).symm⟩

theorem sumF {n : ℕ} [NeZero n] {e : Fin n → Entry}
    (h : ∀ i, NN x (e i)) : NN x (Entry.sumF e) := by
  unfold NN at h
  choose w hw h' using h
  exact ⟨_,Models.sumF hw, by rw [map_sum]; exact Finset.sum_nonneg fun i _ => h' i⟩

theorem square (d n : ℕ) (hd : d ≤ 2) (c : ℕ → ℕ) : NN x (Six.square d 40 34 n c) :=
  let ⟨p,hp,he⟩ := square_correct d 40 34 n c hd (by decide) (by decide)
  ⟨p,hp,he x⟩
end NN

def tri (w : ℕ) (i j k : Fin 6) : Entry :=
  Entry.total (fun n =>
    (((Entry.rat (Labelled.Factory.signed 56 w n) (2^42)).times
        ((Entry.variableAt params i).power (exp n).1)).times
        ((Entry.variableAt params j).power (exp n).2.1)).times
        ((Entry.variableAt params k).power (exp n).2.2)) 35

theorem tri_eq (w : ℕ) (i j k : Fin 6) : Value x (tri w i j k) (val3 w (x i) (x j) (x k)) := by
  unfold tri val3
  apply Value.total
  intro n
  have h := Value.rat (x:=x) (Labelled.Factory.signed 56 w n) (2^42) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact ((h.times ((Value.var i).power _)).times
    ((Value.var j).power _)).times ((Value.var k).power _)

end T22.Moment.QuadCharge
