import T22.ChartFitLift

/-! Evaluate the raised Bernstein data at the Kronecker point by
slices, with the innermost axis using the shortest shifts. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open MvPolynomial Finset CAP CAP.Bernstein Force.Poly
def six (w : ℕ) (f : Fin 6 → ℕ) :=
  Nat.add (f 0) (Nat.shiftLeft
    (Nat.add (Nat.mul 5 (f 1)) (Nat.shiftLeft
      (Nat.add (Nat.mul 10 (f 2)) (Nat.shiftLeft
        (Nat.add (Nat.mul 10 (f 3)) (Nat.shiftLeft
          (Nat.add (Nat.mul 5 (f 4)) (Nat.shiftLeft (f 5) w)) w)) w)) w)) w)

theorem six_eq (w : ℕ) (f : Fin 6 → ℕ) :
    six w f = ∑ i, (Nat.choose 5 i.val) * (2^w)^i.val * f i := by
  have sh (a : ℕ) : Nat.shiftLeft a w = a * 2 ^ w := Nat.shiftLeft_eq a w
  simp only [six,sh,Nat.add_eq,Nat.mul_eq,Fin.sum_univ_succ]
  change _ = 1*(2^w)^0*f 0 + (5*(2^w)^1*f 1 + (10*(2^w)^2*f 2 +
    (10*(2^w)^3*f 3 + (5*(2^w)^4*f 4 + (1*(2^w)^5*f 5 + 0)))))
  ring

def period (n W : ℕ) (s : Fin 3) : ℕ :=
  ![W,W*(n+1),W*((n+1)*(n+1))] s
def raiseFactor (n W : ℕ) :=
  (Nat.mul (Nat.mul (Nat.add 1 (Nat.shiftLeft 1 W))
    (Nat.add 1 (Nat.shiftLeft 1 (Nat.mul W (Nat.succ n)))))
    (Nat.add 1 (Nat.shiftLeft 1 (Nat.mul (Nat.mul W (Nat.succ n)) (Nat.succ n))))) ^ (n-5)

def packed (n W d : ℕ) :=
  frcN d fun z => Nat.mul (raiseFactor n W)
    (six (period n W 2) fun c => six (period n W 1) fun b =>
      six W fun a => data z a b c)

theorem periods (n W : ℕ) (s : Fin 3) :
    kpt W (n+1) s = 2 ^ period n W s := by
  fin_cases s <;> rfl

theorem raised (n W : ℕ) :
    raiseFactor n W = ((1 + 2^period n W 0) * (1+2^period n W 1) *
      (1+2^period n W 2))^(n-5) := by
  have sh (a : ℕ) : Nat.shiftLeft 1 a = 2^a := Nat.one_shiftLeft _
  simp only [raiseFactor,Nat.mul_eq,Nat.add_eq,sh,mul_assoc]
  rfl

theorem rev (g : Fin 6 → Fin 6 → Fin 6 → ℕ) :
    (∑ a, ∑ b, ∑ c, g a b c) = ∑ c, ∑ b, ∑ a, g a b c := by
  rw [sum_comm, sum_comm (f := fun c b => ∑ a, g a b c)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem packed_eq (n W d : ℕ) :
    packed n W d = MvPolynomial.eval (kpt W (n+1)) (poly n d) := by
  have f {α : Type} (x : ℕ) (g : ℕ → α) : frcN x g = g x := rfl
  simp only [packed,f,six_eq,raised,Nat.mul_eq,poly,map_sum,map_mul,eval_C,axis,map_pow,map_add,
    map_one,eval_X,periods,mul_sum]
  rw [rev]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [show period n W 0 = W by rfl,mul_pow,mul_pow]
  ring

theorem represented {n : ℕ} (h : 5 ≤ n) (W d : ℕ) :
    Rep W n (packed n W d) (digits n d) (mass n) :=
  ⟨by simpa only [Nat.mul_assoc] using!
      (packed_eq n W d).trans (eval_kpt W (n+1) (poly n d) (poly_deg h d)),
    fun i _ => digits_bound h d i⟩

end T22.Price.Chart.Fit.Lift
