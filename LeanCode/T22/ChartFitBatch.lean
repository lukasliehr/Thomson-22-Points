import T22.ChartFitCheck
import CAP.Enum.ListSound
import CAPNumeral.Hex

noncomputable section
namespace T22.Price.Chart.Fit.Lift
open CAP CAP.Enum CAP.Bernstein

structure Job where
  weak : Bool
  r : Fin 12
  n : ℕ
  W : ℕ
  h : ℕ
  err : ℕ
  data : ℕ

def Job.result (m : Job) (i j k : ℕ) :=
  accept m.weak m.n m.W m.h m.err m.data i j k m.r

def Job.size (m : Job) := count m.weak false * (count false m.weak * count false m.weak)

def Job.encode (m : Job) (p : ℕ) :=
  let b := count false m.weak
  m.result (p/(b*b)) ((p/b)%b) (p%b)

def Job.go (m : Job) (a n : ℕ) := allBelow (fun i => m.encode (Nat.add a i)) n
def Job.sectionOK (m : Job) (a n : ℕ) := ∀ p, a ≤ p → p < a+n → m.encode p = true
theorem Job.covers {m : Job} {a n : ℕ} (h : m.go a n = true) : m.sectionOK a n :=
  fun p ha hb => by
    have e := (allBelow_iff _ _).mp h (p-a) (by omega)
    simpa only [Nat.add_eq,Nat.add_sub_of_le ha] using e

theorem Job.add {m : Job} {a n k : ℕ} (h : m.sectionOK a n) (g : m.sectionOK (a+n) k) :
    m.sectionOK a (n+k) :=
  fun p ha hb => if e : p < a+n then h p ha e else g p (le_of_not_gt e) (by omega)

theorem Job.result_ok {m : Job} (p : m.sectionOK 0 m.size)
    {i j k : ℕ} (hi : i < count m.weak false)
    (hj : j < count false m.weak) (hk : k < count false m.weak) : m.result i j k = true := by
  let b := count false m.weak
  have h : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hk
  have h1 : k+b*(j+b*i) < b*(b*count m.weak false) := CAP.digit_lt hk (CAP.digit_lt hj hi)
  have h2 : 0 + m.size = b*(b*count m.weak false) := by rw [size]; dsimp [b];ring
  have he := p _ (Nat.zero_le _) (h2.symm ▸ h1)
  change m.result ((k+b*(j+b*i))/(b*b)) (((k+b*(j+b*i))/b)%b) ((k+b*(j+b*i))%b) = true at he
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hk,
      zero_add,Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hj, zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk] at he
  exact he

end T22.Price.Chart.Fit.Lift
