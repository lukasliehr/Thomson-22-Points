import T22.RefCheck
import CAP.Wsos.Gram

/-! Six-variable instance of Lean4CAP's polynomial numerator bounds.
The four-point expression has six products and degree at most four. -/
noncomputable section
namespace T22.Six
open Finset MvPolynomial

abbrev Poly := MvPolynomial (Fin 6) ℝ
abbrev IPoly := MvPolynomial (Fin 6) ℤ
abbrev NPoly := MvPolynomial (Fin 6) ℕ
abbrev Vector6 := Fin 6 → ℝ
abbrev Mon := Fin 6 →₀ ℕ

def Cube (x : Vector6) := ∀ i, |x i| ≤ 1

structure Params where
  W : ℕ
  D : ℕ
  slots : ℕ

def params : Params := ⟨480,4,889⟩
def stride : Fin 6 → ℕ := ![1,53,128,207,216,222]
def pos (_ : Params) (m : Mon) : ℕ := ∑ i, stride i * m i
def degree (m : Mon) : ℕ := ∑ i, m i
def kpt (P : Params) (i : Fin 6) : ℤ := 2^(P.W * stride i)
def ev (P : Params) : IPoly →+* ℤ := eval (kpt P)

structure Sound (P : Params) : Prop where
  layout : ∀ {m n : Mon}, degree m ≤ P.D → degree n ≤ P.D → pos P m = pos P n → m = n
  size : ∀ {m : Mon}, degree m ≤ P.D → pos P m < P.slots
  width : 1 ≤ P.W

theorem prod_kpt (P : Params) (m : Mon) :
    ∏ i, kpt P i ^ m i = (2 : ℤ) ^ (P.W * pos P m) :=
  by simp only [kpt,← pow_mul,mul_assoc,pos,mul_sum,Finset.prod_pow_eq_pow_sum]

theorem ev_eq (P : Params) (F : IPoly) :
    ev P F = ∑ m ∈ F.support, coeff m F * 2 ^ (P.W * pos P m) :=
  by simp only [ev,eval_eq',prod_kpt]

theorem degree_le {F : IPoly} {D : ℕ} (h : F.totalDegree ≤ D) {m : Mon} (hm : m ∈ F.support) :
    degree m ≤ D :=
  by simpa only [degree,Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] using
       (le_totalDegree hm).trans h


/-- The sum of the coefficients of a polynomial with natural coefficients. -/
noncomputable def csum : NPoly →+* ℕ := eval (fun _ => 1)

theorem coeff_le_csum (G : NPoly) (m : Fin 6 →₀ ℕ) : coeff m G ≤ csum G := by
  unfold csum
  rw [eval_eq']
  simp only [one_pow, prod_const_one, mul_one]
  by_cases hm : m ∈ G.support
  · exact single_le_sum (f := fun m => coeff m G) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm]; exact Nat.zero_le _

/-- `G` dominates `F` coefficient by coefficient. -/
def Maj (F : IPoly) (G : NPoly) : Prop := ∀ m, |coeff m F| ≤ ((coeff m G : ℕ) : ℤ)

namespace Maj

variable {F F' : IPoly} {G G' : NPoly}

theorem add (h : Maj F G) (h' : Maj F' G') : Maj (F + F') (G + G') := fun m => by
  rw [coeff_add, coeff_add, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h m) (h' m))

theorem neg (h : Maj F G) : Maj (-F) G := fun m => by
  rw [coeff_neg, abs_neg]; exact h m

theorem sub (h : Maj F G) (h' : Maj F' G') : Maj (F - F') (G + G') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : Maj F G) (h' : Maj F' G') : Maj (F * F') (G * G') := fun m => by
  rw [coeff_mul, coeff_mul, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) (Nat.cast_nonneg _)

theorem C {c : ℤ} {n : ℕ} (h : |c| ≤ n) : Maj (MvPolynomial.C c) (MvPolynomial.C n) := fun m => by
  rw [coeff_C, coeff_C]
  split_ifs
  · exact h
  · simp

theorem X (i : Fin 6) : Maj (MvPolynomial.X i) (MvPolynomial.X i) := fun m => by
  rw [coeff_X, coeff_X]
  split_ifs <;> simp

theorem zero : Maj 0 0 := fun m => by simp

theorem one : Maj 1 1 := by simpa using C (c := 1) (n := 1) (by simp)

theorem pow (h : Maj F G) : ∀ n : ℕ, Maj (F ^ n) (G ^ n)
  | 0 => by simpa using one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (pow h n).mul h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → IPoly) (g : ι → NPoly) (h : ∀ i ∈ s, Maj (f i) (g i)) :
    Maj (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem support_subset (h : Maj F G) : ∀ m ∈ F.support, m ∈ G.support := fun m hm => by
  rw [mem_support_iff] at hm ⊢
  intro h0
  have := h m
  rw [h0, Nat.cast_zero] at this
  exact hm (abs_nonpos_iff.mp this)

theorem totalDegree_le (h : Maj F G) : F.totalDegree ≤ G.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  exact Finset.le_sup (f := fun s => s.sum fun _ e => e) (h.support_subset m hm)

theorem coeff_le (h : Maj F G) (m : Fin 6 →₀ ℕ) : |coeff m F| ≤ (csum G : ℤ) :=
  (h m).trans (by exact_mod_cast coeff_le_csum G m)

end Maj

/-- `F` has total degree at most `deg`, and it is dominated by a polynomial whose coefficients
have a sum of at most `B`. -/
def Bd (F : IPoly) (B deg : ℕ) : Prop := ∃ G : NPoly, Maj F G ∧ csum G ≤ B ∧ G.totalDegree ≤ deg

namespace Bd

variable {F F' : IPoly} {B B' d d' : ℕ}

theorem mono (h : Bd F B d) (hB : B ≤ B') (hd : d ≤ d') : Bd F B' d' := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact ⟨G, h1, h2.trans hB, h3.trans hd⟩

theorem add (h : Bd F B d) (h' : Bd F' B' d) : Bd (F + F') (B + B') d := by
  obtain ⟨G, h1, h2, h3⟩ := h
  obtain ⟨G', h1', h2', h3'⟩ := h'
  refine ⟨G + G', h1.add h1', ?_, (totalDegree_add _ _).trans (max_le h3 h3')⟩
  rw [map_add]; exact add_le_add h2 h2'

theorem sub (h : Bd F B d) (h' : Bd F' B' d) : Bd (F - F') (B + B') d := by
  obtain ⟨G, h1, h2, h3⟩ := h
  obtain ⟨G', h1', h2', h3'⟩ := h'
  refine ⟨G + G', h1.sub h1', ?_, (totalDegree_add _ _).trans (max_le h3 h3')⟩
  rw [map_add]; exact add_le_add h2 h2'

theorem neg (h : Bd F B d) : Bd (-F) B d := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact ⟨G, h1.neg, h2, h3⟩

theorem mul (h : Bd F B d) (h' : Bd F' B' d') : Bd (F * F') (B * B') (d + d') := by
  obtain ⟨G, h1, h2, h3⟩ := h
  obtain ⟨G', h1', h2', h3'⟩ := h'
  refine ⟨G * G', h1.mul h1', ?_, (totalDegree_mul _ _).trans (add_le_add h3 h3')⟩
  rw [map_mul]; exact Nat.mul_le_mul h2 h2'

theorem C {c : ℤ} {n : ℕ} (h : |c| ≤ n) : Bd (MvPolynomial.C c) n 0 :=
  ⟨MvPolynomial.C n, Maj.C h, by simp [csum], (totalDegree_C n).le⟩

theorem natCast (n : ℕ) : Bd (MvPolynomial.C (n : ℤ)) n 0 := C (by simp)

theorem zero : Bd 0 0 0 := by simpa using natCast 0

theorem one : Bd 1 1 0 := by simpa using natCast 1

theorem X (i : Fin 6) : Bd (MvPolynomial.X i) 1 1 :=
  ⟨MvPolynomial.X i, Maj.X i, by simp [csum], by simp⟩

theorem smul (c : ℕ) (h : Bd F B d) : Bd (MvPolynomial.C (c : ℤ) * F) (c * B) d := by
  simpa using (natCast c).mul h

theorem pow (h : Bd F B d) : ∀ n : ℕ, Bd (F ^ n) (B ^ n) (d * n)
  | 0 => by simpa using one
  | n + 1 => by
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact (pow h n).mul h

theorem totalDegree_le (h : Bd F B d) : F.totalDegree ≤ d := by
  obtain ⟨G, h1, _, h3⟩ := h
  exact h1.totalDegree_le.trans h3

theorem coeff_le (h : Bd F B d) (m : Fin 6 →₀ ℕ) : |coeff m F| ≤ (B : ℤ) := by
  obtain ⟨G, h1, h2, _⟩ := h
  exact (h1.coeff_le m).trans (by exact_mod_cast h2)

theorem congr {G : IPoly} (h : Bd F B d) (hF : F = G) : Bd G B d := hF ▸ h

end Bd
end T22.Six
