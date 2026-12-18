import T22.ChartFitBatch

/-! The comparison uses the natural-number width limit for both arrays
and for both directions of the absolute error. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open Finset CAP CAP.Bernstein

variable {W n m k a b z : ℕ} {f g : ℕ → ℕ}

theorem rep_add (h : Rep W n a f m) (l : Rep W n b g k) :
    Rep W n (a+b) (fun i => f i + g i) (m+k) :=
  ⟨by rw [packSum_add,←h.1,←l.1],fun i hi => Nat.add_le_add (h.2 i hi) (l.2 i hi)⟩

theorem rep_mul (z : ℕ) (h : Rep W n a f m) :
    Rep W n (z*a) (fun i => z * f i) (z*m) :=
  ⟨by rw [packSum_mul,←h.1],fun i hi => Nat.mul_le_mul_left z (h.2 i hi)⟩

theorem rep_j (p : Params) : Rep p.V p.n (binomJ p) (cJ p.n) (2^(3*p.n)) :=
  ⟨binomJ_eq p,fun i _ => cJ_le _ i⟩

theorem rep_le (u : 1 ≤ W) (h : Rep W n a f m) (l : Rep W n b g k)
    (ha : m < 2^(W-1)) (hb : k < 2^(W-1)) (t : UniPos.geTest W (cube n) b a = true)
    {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Phi (n+1) (weights n x y z) f ≤ Phi (n+1) (weights n x y z) g := by
  have hpt (i : ℕ) : point x y z i ∈ Set.Icc (0:ℝ) 1 := by
    unfold point;split_ifs <;> assumption
  have nn := W3_hw_nonneg n (fun i => 1-point x y z i) (point x y z)
    (fun i => sub_nonneg.mpr (hpt i).2) (fun i => (hpt i).1)
  exact Phi_mono (n+1) _ nn (UniPos.geTest_sound W _ g f u
    (fun i he => (l.2 i he).trans_lt hb) (fun i he => (h.2 i he).trans_lt ha)
    (by rw [← h.1,← l.1]; exact t))

def charge (p : Params) := factor p * binomJ p
def pos (p : Params) (X : ℕ) := rootP p X + 268435456 * charge p
def neg (p : Params) (X d : ℕ) := rootN p X + factor p * packed p.n p.V d

theorem get_checks {p : Params} {e X d : ℕ} (h : compare p e X d = true) :
    rootBound p + factor p * (mass p.n + (268435456+e) * 2^(3*p.n)) < 2^(p.V-1) ∧
    UniPos.geTest p.V (cube p.n) (pos p X + e*charge p) (neg p X d) = true ∧
    UniPos.geTest p.V (cube p.n) (neg p X d + e*charge p) (pos p X) = true := by
  have sh (x n : ℕ) : Nat.shiftLeft x n = x * 2^n := Nat.shiftLeft_eq x n
  have use {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  simp only [compare,room,use,sh,Bool.and_eq_true,Nat.blt_eq,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,
    one_mul] at h
  simpa only [pos,neg,charge,mul_comm 268435456,show (2:ℕ)^28 = 268435456 by decide] using h

theorem balance {p : Params} {e X d : ℕ} (h : compare p e X d = true)
    (u : 1 ≤ p.V) (hn : 5 ≤ p.n)
    (hp : Rep p.V p.n (rootP p X) f (rootBound p))
    (hm : Rep p.V p.n (rootN p X) g (rootBound p))
    {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |Phi (p.n+1) (weights p.n x y z) f - Phi (p.n+1) (weights p.n x y z) g -
      (factor p:ℝ)*(raw d x y z-2^28)| ≤ (factor p:ℝ)*e := by
  obtain ⟨hc,ha,hb⟩ := get_checks h
  have j := rep_mul (factor p) (rep_j p)
  have P := rep_add hp (rep_mul 268435456 j)
  have N := rep_add hm (rep_mul (factor p) (represented hn p.V d))
  have E := rep_mul e j
  have bP : rootBound p + 268435456*(factor p*2^(3*p.n))+ e*(factor p*2^(3*p.n)) < 2^(p.V-1) :=
    lt_of_le_of_lt (by nlinarith only [Nat.zero_le (factor p * mass p.n)]) hc
  have bN : rootBound p + factor p*mass p.n + e*(factor p*2^(3*p.n)) < 2^(p.V-1) :=
    lt_of_le_of_lt (by nlinarith only [Nat.zero_le (factor p * 2^(3*p.n))]) hc
  have h₁ := rep_le u N (rep_add P E) (lt_of_le_of_lt (Nat.le_add_right _ _) bN) bP ha hx hy hz
  have h₂ := rep_le u P (rep_add N E) (lt_of_le_of_lt (Nat.le_add_right _ _) bP) bN hb hx hy hz
  have hj : Phi (p.n + 1) (weights p.n x y z) (cJ p.n) = 1 :=
    (Phi_cJ _ _ _).trans (by simp)
  simp only [Phi_add,Phi_smul,hj,Nat.cast_ofNat,mul_one,exact_value hn] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end T22.Price.Chart.Fit.Lift
