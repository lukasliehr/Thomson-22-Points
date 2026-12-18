import T22.ChartFitLine

/-! An integer comparison on a cell certifies its entire closed
parameter cube. The scaling takes account of all three grid spacings. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift
open CAP CAP.Bernstein Finset

theorem root_value (p : Params) (d : ℕ) (x y z u v t : ℝ)
    (hx : p.q1*x = p.c1 + p.w1*u - p.o1)
    (hy : p.q2*y = p.c2 + p.w2*v - p.o2)
    (hz : p.q3*z = p.c3 + p.w3*t - p.o3) :
    let r := point u v t
    let w := hwω p.n (subU p (fun i => 1-r i) r) (subV p (fun i => 1-r i) r)
    Phi (p.n+1) w (slot p.V d) - Phi (p.n+1) w (fun _ => 2^(p.aH-1)) =
      ((p.q1:ℝ)*(p.q2*p.q3))^p.n * pEval p d x y z := by
  let r := point u v t
  let s := fun i => 1 - r i
  have h1 : subV p s r 0 = p.q1*x := by rw [hx];simp [subV,s,r,point]
  have h2 : subV p s r 1 = p.q2*y := by rw [hy];simp [subV,s,r,point]
  have h3 : subV p s r 2 = p.q3*z := by rw [hz];simp [subV,s,r,point]
  have hu (i : ℕ) : subU p s r i = ((if i=0 then p.q1 else if i=1 then p.q2 else p.q3:ℕ):ℝ) :=
    by simp [subU,s]
  refine (Phi_data p d (subU p s r) (subV p s r)).trans ?_
  simp only [h1,h2,h3,hu,pEval,ite_true,ite_false,show ¬(1:ℕ) = 0 by decide,
    show ¬(2:ℕ) = 0 by decide,show ¬(2:ℕ) = 1 by decide,mul_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [hw_scale p.n _ (Nat.lt_succ_iff.mp (mem_range.mp hi)),
    hw_scale p.n _ (Nat.lt_succ_iff.mp (mem_range.mp hj)),
    hw_scale p.n _ (Nat.lt_succ_iff.mp (mem_range.mp hk)),mul_pow,mul_pow]
  ring

def localCoord (m i : ℕ) (x : ℝ) := (2*(i+x)-m)/m

theorem axis_scale {m : ℕ} (h : 1 ≤ m) (i : ℕ) (x : ℝ) :
    (m:ℝ)*localCoord m i x = ((2*i-m:ℕ):ℝ) + 2*x - ((m-2*i:ℕ):ℝ) := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [localCoord,mul_div_cancel₀ _ hm]
  rcases le_total (2*i) m with e|e
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_sub e]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_sub e]
    push_cast
    ring

theorem fac_eq (p : Params) :
    (factor p:ℝ) = ((p.q1:ℝ)*((p.q2:ℝ)*(p.q3:ℝ)))^p.n * 2^26 := by
  let base : ℕ := p.q1*(p.q2*p.q3)
  have h : factor p = base^p.n * 2^26 := Nat.shiftLeft_eq (base ^ p.n) 26
  rw [h]
  simp only [base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem compare_ok {p : Params} {X d e : ℕ} (u v t : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x y z : ℝ) (hx : p.q1*x = p.c1 + p.w1*u - p.o1)
    (hy : p.q2*y = p.c2 + p.w2*v - p.o2)
    (hz : p.q3*z = p.c3 + p.w3*t - p.o3)
    (hw : 1 ≤ p.V) (hn : 5 ≤ p.n) (q₁ : 1 ≤ p.q1) (q₂ : 1 ≤ p.q2) (q₃ : 1 ≤ p.q3)
    (ha : dataOk p X = true) (h : compare p e X d = true) :
    |pEval p X x y z / 2^26 - (raw d u v t-2^28)| ≤ (e:ℝ) := by
  have lim := (get_checks h).1
  have hB := lt_of_le_of_lt (Nat.le_add_right _ _) lim
  obtain ⟨f,g,hf,hg,eq⟩ := root_rep p X hw q₁ q₂ q₃ ha hB
  have K := balance h hw hn hf hg hu hv ht
  have key := (eq (fun i => 1-point u v t i) (point u v t)).trans
    (root_value p X x y z u v t hx hy hz)
  have fac := fac_eq p
  have ep : (0:ℝ) < p.q1 := by exact_mod_cast q₁
  have eqp : (0:ℝ) < p.q2 := by exact_mod_cast q₂
  have er : (0:ℝ) < p.q3 := by exact_mod_cast q₃
  have hm : (0:ℝ) < factor p := by rw [fac];positivity
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm]
  rw [show (factor p:ℝ)*(pEval p X x y z /2^26 - (raw d u v t-2^28)) =
    Phi (p.n+1) (weights p.n u v t) f - Phi (p.n+1) (weights p.n u v t) g -
      (factor p:ℝ)*(raw d u v t-2^28) by unfold weights;rw [key,fac];ring]
  exact K

end T22.Price.Chart.Fit.Lift
