import T22.ScalarSound
import CAP.Enum.ListSound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum

/-! The degree-nine test at ten integer nodes.
The nodes need not lie in the interval on which nonnegativity is used.
This keeps the interpolation part entirely in integer arithmetic. -/
noncomputable section
namespace T22.Rank
open Polynomial Finset CAP.Enum Thomson22.Scalar

def PolyFn (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x : ℝ, p.eval x = f x

variable {n m : ℕ} {f h : ℝ → ℝ}

theorem PolyFn.const (a : ℝ) (n : ℕ) : PolyFn n (fun _ => a) :=
  ⟨C a, by simp, fun x => eval_C⟩

theorem PolyFn.variable : PolyFn 1 (fun x => x) :=
  ⟨X, natDegree_X_le, fun _ => eval_X⟩

theorem PolyFn.raise (ha : PolyFn n f) (hn : n ≤ m) : PolyFn m f :=
  let ⟨p,hp,e⟩ := ha
  ⟨p, hp.trans hn, e⟩

theorem PolyFn.add (ha : PolyFn n f) (hb : PolyFn n h) : PolyFn n (fun x => f x + h x) :=
  let ⟨p,hp,e⟩ := ha
  let ⟨q,hq,d⟩ := hb
  ⟨p+q, natDegree_add_le_of_degree_le hp hq, fun x => by rw [eval_add, e, d]⟩

theorem PolyFn.sub (ha : PolyFn n f) (hb : PolyFn n h) : PolyFn n (fun x => f x - h x) :=
  let ⟨p,hp,e⟩ := ha
  let ⟨q,hq,d⟩ := hb
  ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq), fun x => by rw [eval_sub, e, d]⟩

theorem PolyFn.mul (ha : PolyFn n f) (hb : PolyFn m h) : PolyFn (n+m) (fun x => f x * h x) :=
  let ⟨p,hp,e⟩ := ha
  let ⟨q,hq,d⟩ := hb
  ⟨p*q, natDegree_mul_le_of_le hp hq, fun x => by rw [eval_mul, e, d]⟩

theorem PolyFn.scale (a : ℝ) (ha : PolyFn n f) : PolyFn n (fun x => a * f x) :=
  ((PolyFn.const a 0).mul ha).raise (zero_add n).le

theorem PolyFn.power (ha : PolyFn 1 f) (k : ℕ) : PolyFn k (fun x => f x ^ k) :=
  let ⟨p,hp,e⟩ := ha
  ⟨p^k, natDegree_pow_le.trans ((Nat.mul_le_mul_left k hp).trans (Nat.mul_one k).le),
    fun x => by rw [eval_pow, e]⟩

theorem PolyFn.agree (ha : PolyFn 9 f) (hb : PolyFn 9 h)
    (hc : ∀ k : ℕ, k < 10 → f k = h k) (x : ℝ) : f x = h x :=
  let ⟨p,hp,e⟩ := ha
  let ⟨q,hq,d⟩ := hb
  have deg (r : ℝ[X]) (hr : r.natDegree ≤ 9) : r.degree < ↑(range 10).card :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using Nat.lt_succ_of_le hr))
  have eq : p = q := Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun i : ℕ => (i : ℝ))
    (range 10) (fun _ _ _ _ a => Nat.cast_injective a) (deg p hp) (deg q hq)
    (fun i hi => (e i).trans ((hc i (mem_range.mp hi)).trans (d i).symm))
  (e x).symm.trans ((congrArg (Polynomial.eval x) eq).trans (d x))

def bint : ℕ → List ℤ → ℤ → ℤ
  | 0, l, _ => l.headD 0
  | n+1, l, x => (1-x) * bint n l x + x * bint n l.tail x

theorem bint_cast (x : ℤ) : ∀ (n : ℕ) (l : List ℤ),
    (bint n l x : ℝ) = ev n l (1-x) x
  | 0, l => rfl
  | n+1, l => by simp only [bint, ev, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_one, bint_cast x n]

theorem bern_degree : ∀ (n : ℕ) (l : List ℤ), PolyFn n (fun x => ev n l (1-x) x)
  | 0, l => PolyFn.const _ _
  | n+1, l => by
    simpa only [ev, Nat.one_add] using!
      ((((PolyFn.const 1 1).sub PolyFn.variable).mul (bern_degree n l)).add
        (PolyFn.variable.mul (bern_degree n l.tail)))

theorem interp {p : ℝ → ℝ} {u : ℕ → ℤ} {g d : ℕ} {l : List ℤ}
    (hp : PolyFn 9 p) (hl : l.length-1 ≤ 9) (hd : 0 < d)
    (hu : ∀ k : ℕ, (u k : ℝ) = d * p k)
    (hc : allBelow (fun k => g * u k == d * bint (l.length-1) l k) 10 = true) (x : ℝ) :
    (g:ℝ) * p x = ev (l.length-1) l (1-x) x :=
  have eq (k : ℕ) (hk : k < 10) : (g:ℝ) * p k = ev (l.length-1) l (1-k) k :=
    have hb := congrArg (fun z : ℤ => (z : ℝ)) (eq_of_beq ((allBelow_iff _ _).mp hc k hk))
    have he : (g:ℝ) * (d * p k) = d * ev (l.length-1) l (1-k) k := by
      simpa only [Int.cast_mul, Int.cast_natCast, bint_cast, hu] using! hb
    mul_left_cancel₀ (Nat.cast_pos.mpr hd : (0:ℝ) < d).ne' ((mul_left_comm _ _ _).trans he)
  (hp.scale g).agree ((bern_degree _ _).raise hl) eq x

theorem interp_bound {p : ℝ → ℝ} {u : ℕ → ℤ} {g d : ℕ} {l : List ℤ} {q : ℤ} {t : Cuts}
    (hp : PolyFn 9 p) (hd : 0 < d) (hu : ∀ k : ℕ, (u k : ℝ) = d * p k)
    (hc : allBelow (fun k => g * u k == d * bint (l.length-1) l k) 10 = true)
    (accepted : check q g l t = true) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (q : ℝ) ≤ 1000000 * p x :=
  have hs : (0 < g ∧ (l.length = 10 ∨ l.length = 8)) ∧
      ok t (l.map (fun n => 1000000*n - q*g)) = true := by simpa [check] using accepted
  have hv := interp hp (by omega : l.length-1 ≤ 9) hd hu hc x
  have h := check_sound accepted hx hx'
  by simpa only [← hv, mul_left_comm (1000000:ℝ), mul_div_cancel_left₀ _
        (Nat.cast_pos.mpr hs.1.1 : (0:ℝ) < g).ne'] using! h

end T22.Rank
