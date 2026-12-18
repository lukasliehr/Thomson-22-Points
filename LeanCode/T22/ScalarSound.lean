import T22.Scalar
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Thomson22.Scalar
open Cuts

/-- Homogeneous Bernstein evaluation, with the first entry weighted by x^n. -/
def ev : Nat → List Int → ℝ → ℝ → ℝ
  | 0, l, _, _ => (l.headD 0 : ℝ)
  | n+1, l, x, y => x * ev n l x y + y * ev n l.tail x y

variable (x y : ℝ)

lemma ev_nil : ∀ n, ev n [] x y = 0
  | 0 => by simp [ev]
  | n+1 => by simp [ev, ev_nil n]

lemma len_next : ∀ l : List Int, (next l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a::b::l => by simp [next, len_next (b::l)]

lemma len_half : ∀ (n : Nat) (l : List Int), n < l.length → (half n l).length = n+1
  | _, [], h => False.elim ((Nat.not_lt_zero _) h)
  | 0, _::_, _ => rfl
  | n+1, a::l, h => congrArg Nat.succ
      (len_half n (next (a::l)) ((len_next (a::l)).symm ▸ Nat.lt_of_succ_lt_succ h))

lemma ev_add : ∀ (n : Nat) (l : List Int), n+1 < l.length →
    ev n (next l) x y = ev n l x y + ev n l.tail x y
  | _, [], h => False.elim ((Nat.not_lt_zero _) h)
  | _, [_], h => False.elim ((Nat.not_lt_zero _) (Nat.lt_of_succ_lt_succ h))
  | 0, a::b::l, _ => by simp [ev,next]
  | n+1, a::b::l, h =>
    calc
      _ = x * (ev n (a::b::l) x y + ev n (b::l) x y) +
          y * (ev n (b::l) x y + ev n l x y) :=
          congrArg₂ (· + ·) (congrArg (x * ·) (ev_add n (a::b::l) (Nat.lt_of_succ_lt h)))
            (congrArg (y * ·) (ev_add n (b::l) (Nat.lt_of_succ_lt_succ h)))
      _ = _ := by simp only [ev,List.tail_cons,mul_add,add_assoc,add_left_comm,add_comm]

lemma ev_scale : ∀ (k d : Nat) (l : List Int), k ≤ d →
    ev k (half (d+1) l) x y = 2 * ev k (half d l) x y
  | _, _, [], _ => by simp [half, ev_nil]
  | 0, 0, a::l, _ => by simp [half,ev]
  | 0, d+1, a::l, _ => by simp [half,ev,pow_succ',mul_assoc]
  | k+1, d+1, a::l, h =>
    calc
      _ = x * (2 * ev k (half (d+1) (a::l)) x y) +
          y * (2 * ev k (half d (next (a::l))) x y) :=
        congrArg₂ (· + ·) (congrArg (x * ·) (ev_scale k (d+1) (a::l) (Nat.le_of_succ_le h)))
          (congrArg (y * ·) (ev_scale k d (next (a::l)) (Nat.le_of_succ_le_succ h)))
      _ = _ := by simp only [ev,half,List.tail_cons,mul_add,mul_left_comm,mul_comm]

lemma ev_half : ∀ (n : Nat) (l : List Int), n < l.length →
    ev n (half n l) x y = ev n l (2*x+y) y
  | _, [], h => False.elim ((Nat.not_lt_zero _) h)
  | 0, a::l, _ => rfl
  | n+1, a::l, h =>
    calc
      _ = x * (2 * ev n (a::l) (2*x+y) y) +
          y * (ev n (a::l) (2*x+y) y + ev n l (2*x+y) y) :=
        congrArg₂ (· + ·)
          (congrArg (x * ·) ((ev_scale x y n n (a::l) le_rfl).trans
            (congrArg (2 * ·) (ev_half n (a::l) (Nat.lt_of_succ_lt h)))))
          (congrArg (y * ·) ((ev_half n (next (a::l))
            ((len_next (a::l)).symm ▸ Nat.lt_of_succ_lt_succ h)).trans
            (ev_add (2*x+y) y n (a::l) h)))
      _ = _ := by simp only [ev,List.tail_cons,mul_add,add_mul,add_assoc,mul_comm,mul_assoc]

lemma ev_cut : ∀ (n : Nat) (l : List Int), n+1 < l.length →
    ev n l.dropLast x y = ev n l x y
  | _, [], h => False.elim ((Nat.not_lt_zero _) h)
  | _, [_], h => False.elim ((Nat.not_lt_zero _) (Nat.lt_of_succ_lt_succ h))
  | 0, _::_::_, _ => rfl
  | n+1, a::b::l, h =>
    congrArg₂ (· + ·) (congrArg (x * ·) (ev_cut n (a::b::l) (Nat.lt_of_succ_lt h)))
      (congrArg (y * ·) (ev_cut n (b::l) (Nat.lt_of_succ_lt_succ h)))

lemma ev_rev : ∀ (n : Nat) (l : List Int), l.length = n+1 →
    ev n l.reverse x y = ev n l y x
  | 0, [a], _ => rfl
  | n+1, l, h =>
    calc
      _ = x * ev n l.tail y x + y * ev n l.dropLast y x :=
        congrArg₂ (· + ·)
          (congrArg (x * ·) ((ev_cut x y n l.reverse (by simp [h])).symm.trans
            ((congrArg (fun a => ev n a x y) List.dropLast_reverse).trans
              (ev_rev n l.tail (by simp [h])))))
          (congrArg (y * ·) ((congrArg (fun a => ev n a x y) List.tail_reverse).trans
            (ev_rev n l.dropLast (by simp [h]))))
      _ = _ := by rw [ev_cut y x n l (by simp [h]), add_comm, ev]

lemma ev_right (n : Nat) (l : List Int) (h : l.length = n+1) :
    ev n (half n l.reverse).reverse x y = ev n l x (2*y+x) :=
  have le : n < l.reverse.length := by simp [h]
  (ev_rev x y n _ (len_half n _ le)).trans
    ((ev_half y x n _ le).trans (ev_rev (2*y+x) x n l h))

lemma ev_pos (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ (n : Nat) (l : List Int),
    (∀ a ∈ l, 0 ≤ a) → 0 ≤ ev n l x y
  | 0, [], _ => by simp [ev]
  | 0, a::l, h => Int.cast_nonneg (h a List.mem_cons_self)
  | n+1, l, h =>
      add_nonneg (mul_nonneg hx (ev_pos hx hy n l h))
        (mul_nonneg hy (ev_pos hx hy n _ (fun a ha => h a (List.mem_of_mem_tail ha))))


/-- The two transforms cover the whole nonnegative quadrant, including x=y. -/
theorem ok_nonneg (n : Nat) : ∀ (t : Cuts) (l : List Int) (u v : ℝ),
    l.length = n+1 → ok t l = true → 0 ≤ u → 0 ≤ v → 0 ≤ ev n l u v
  | leaf, l, u, v, _, h, hu, hv =>
      ev_pos u v hu hv n l (fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha))
  | fork L R, l, u, v, hl, h, hu, hv =>
    have hh : ok L (half n l) = true ∧ ok R (half n l.reverse).reverse = true := by
      simpa [ok, hl] using h
    (le_total v u).elim
      (fun e =>
        have he := ok_nonneg n L _ ((u-v)/2) v (len_half n l (by simp [hl])) hh.1
          (div_nonneg (sub_nonneg.mpr e) (le_of_lt zero_lt_two)) hv
        have eq : 2*((u-v)/2)+v=u := by ring
        (show ev n (half n l) ((u-v)/2) v = ev n l u v from
          (ev_half _ _ n l (by simp [hl])).trans (congrArg (fun w => ev n l w v) eq)) ▸ he)
      (fun e =>
        have he := ok_nonneg n R _ u ((v-u)/2)
          (List.length_reverse.trans (len_half n l.reverse (by simp [hl]))) hh.2 hu
          (div_nonneg (sub_nonneg.mpr e) (le_of_lt zero_lt_two))
        have eq : 2*((v-u)/2)+u=v := by ring
        (show ev n (half n l.reverse).reverse u ((v-u)/2) = ev n l u v from
          (ev_right _ _ n l hl).trans (congrArg (fun w => ev n l u w) eq)) ▸ he)

def shift (q : Int) (g : Nat) (z : Int) := 1000000*z - q*g

lemma ev_shift (hxy : x+y=1) (q : Int) (g : Nat) : ∀ (n : Nat) (l : List Int),
    n < l.length → ev n (l.map (shift q g)) x y =
      1000000 * ev n l x y - (q : ℝ)*g
  | _, [], h => False.elim ((Nat.not_lt_zero _) h)
  | 0, a::l, _ => by simp [ev,shift]
  | n+1, a::l, h =>
    calc
      _ = x * (1000000 * ev n (a::l) x y - (q:ℝ)*g) +
          y * (1000000 * ev n l x y - (q:ℝ)*g) :=
        congrArg₂ (· + ·) (congrArg (x * ·) (ev_shift hxy q g n (a::l) (Nat.lt_of_succ_lt h)))
          (congrArg (y * ·) (ev_shift hxy q g n l (Nat.lt_of_succ_lt_succ h)))
      _ = 1000000 * (x * ev n (a::l) x y + y * ev n l x y) -
          (q:ℝ)*g*(x+y) := by ring
      _ = _ := by rw [hxy, mul_one, ev, List.tail_cons]

/-- A checked integer tree bounds its real Bernstein polynomial on the entire
unit interval. The polynomial's common denominator is g. -/
theorem check_sound {q : Int} {g : Nat} {l : List Int} {t : Cuts}
    (accepted : check q g l t = true) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (q : ℝ) ≤ 1000000 * ev (l.length-1) l (1-z) z / g :=
  have data : (0 < g ∧ (l.length = 10 ∨ l.length = 8)) ∧
      ok t (l.map (fun n => 1000000*n - q*g)) = true := by simpa [check] using accepted
  have len : l.length-1 < l.length := by omega
  have exactLen : (l.map (shift q g)).length = l.length-1+1 :=
    Eq.trans (List.length_map (shift q g)) (by omega)
  have pos := ok_nonneg _ t _ (1-z) z exactLen data.2 (sub_nonneg.mpr hz') hz
  have eq := ev_shift (1-z) z (sub_add_cancel _ _) q g _ _ len
  (le_div_iff₀ (Nat.cast_pos.mpr data.1.1)).mpr (sub_nonneg.mp (eq ▸ pos))

end Thomson22.Scalar
