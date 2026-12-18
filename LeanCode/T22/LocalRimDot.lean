import T22.LocalRimKernel

/-! Evaluate a split Gram row with shifts. The monomials in each
row have coefficient norm one, so the same a priori bound works
before assembling any of the real or integer polynomials. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Rapid
open T22.Labelled.Kronecker MvPolynomial Finset
open CAP.Wsos (Params Bd ev kpt)
abbrev ZPoly := CAP.Wsos.Poly

def d (n : ℕ) := if n ≤ 1 then 0 else if n ≤ 4 then 1 else 2

def mon : ℕ → ZPoly
  | 0 => 1
  | 1 => X 2
  | 2 => X 1
  | 3 => X 0
  | 4 => X 2 ^ 2
  | 5 => X 1 * X 2
  | 6 => X 1 ^ 2
  | 7 => X 0 * X 2
  | 8 => X 0 * X 1
  | _ => X 0 ^ 2

def offset (P : Params) : ℕ → ℕ
  | 0 => 0
  | 1 => P.W*P.k2
  | 2 => P.W*P.k1
  | 3 => P.W
  | 4 => P.W*P.k2 + P.W*P.k2
  | 5 => P.W*P.k1 + P.W*P.k2
  | 6 => P.W*P.k1 + P.W*P.k1
  | 7 => P.W + P.W*P.k2
  | 8 => P.W + P.W*P.k1
  | _ => P.W+P.W

private theorem bd_mon (i : ℕ) : Bd (mon i) 1 (d (i+1)) :=
  match i with
  | 0 => Bd.one
  | 1 => Bd.X 2
  | 2 => Bd.X 1
  | 3 => Bd.X 0
  | 4 => by simpa only [mon,sq] using! (Bd.X (2:Fin 3)).mul (Bd.X 2)
  | 5 => (Bd.X 1).mul (Bd.X 2)
  | 6 => by simpa only [mon,sq] using! (Bd.X (1:Fin 3)).mul (Bd.X 1)
  | 7 => (Bd.X 0).mul (Bd.X 2)
  | 8 => (Bd.X 0).mul (Bd.X 1)
  | m+9 =>
    have hd : d (m+9+1) = 2 := by unfold d; split_ifs <;> omega
    by
      rw [hd,mon,sq]
      · exact (Bd.X 0).mul (Bd.X 0)
      all_goals omega

theorem mon_ok (P : Params) (i : ℕ) :
    liftZ (mon i) = (Code.mono i).poly ∧ ev P (mon i) = 2^(offset P i) ∧
      Bd (mon i) 1 (d (i+1)) := by
  have hX (j : Fin 3) : liftZ (X j) = X j := by simp [liftZ]
  refine ⟨?_,?_,bd_mon i⟩
  have cp (a b : Code) : (a*b).poly = a.poly*b.poly := rfl
  have cq (a : Code) : (a^2).poly = a.poly^2 := rfl
  have ex (j : Fin 3) : (Code.axis j).poly = X j := rfl
  · rcases i with _|_|_|_|_|_|_|_|_|n <;>
      simp only [mon,Code.mono,cp,cq,ex,hX,map_mul,map_one,map_pow,show (1:Code).poly = 1 from rfl]
  · rcases i with _|_|_|_|_|_|_|_|_|n <;>
      simp only [mon,offset,ev,eval_X,map_mul,map_one,kpt,
        show ![2 ^ P.W, 2 ^ (P.W * P.k1), 2 ^ (P.W * P.k2)] (2:Fin 3) = (2:ℤ)^(P.W*P.k2) from rfl,
        pow_add,pow_zero,sq,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem signed_bound (v n : ℕ) : |Factory.signed 48 v n| ≤ ((2^48:ℕ):ℤ) :=
  have h : Nat.land (2^47-1) (CAP.slot 48 v n) < 2^48 :=
    lt_of_le_of_lt Nat.and_le_right (CAP.slot_lt _ _ _)
  have b := Int.ofNat_le.mpr h.le
  by simp only [Factory.signed,show 48-1=47 by rfl]; split <;>
       simp only [abs_neg,Int.abs_natCast] <;> exact b

def accum (f : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i x => x + f i)
theorem accum_eq (f : ℕ → ℤ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => exact (congrArg (· + f n) ih).trans (sum_range_succ f n).symm

def lane (P : Params) (h n start : ℕ) : Entry :=
  ⟨2^40,d n,n * 2^48,accum (fun j => Factory.signed 48 h (start+j) <<< offset P j) n⟩

def line (h n start : ℕ) :=
  Code.sum n fun j => Code.rat (Factory.signed 48 h (start+j)) (2^40) * Code.mono j

theorem lane_ok (h n start : ℕ) (P : Params) :
    Models P (lane P h n start) (line h n start).poly := by
  let a := fun j => Factory.signed 48 h (start+j)
  let f := fun j => C (a j) * mon j
  refine ⟨show 0 < 2^40 by decide, ∑ j ∈ range n, f j,?_,?_,?_⟩
  · have hb (j) (hj : j ∈ range n) : Bd (f j) (2^48) (d n) :=
      ((Bd.C (signed_bound h (start+j))).mul (mon_ok P j).2.2).mono
        (by simp) (by have := mem_range.mp hj; unfold d; split_ifs <;> omega)
    simpa only [lane,card_range] using Bd.sum_le (range n) f (2^48) (d n) hb
  · simp only [f,map_sum,map_mul,(mon_ok P _).2.1,lane,accum_eq,Int.shiftLeft_eq]
    exact sum_congr rfl fun j _ => congrArg (· * _) (eval_C _)
  · have e (z : ℤ) (x : Code) :
        (Code.rat z (2^40)*x).poly = C ((z:ℝ)/((2^40:ℕ):ℝ)) * x.poly := rfl
    have eC (z : ℤ) : liftZ (C z) = C (z:ℝ) := by simp [liftZ]
    change _ = C ((2^40:ℕ):ℝ) * ∑ j ∈ range n,
      (Code.rat (a j) (2^40)*Code.mono j).poly
    simp only [f,map_sum,map_mul,eC,e,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [(mon_ok P j).1,←mul_assoc,←C_mul,mul_div_cancel₀ _ (by norm_num : ((2^40:ℕ):ℝ) ≠ 0)]

def square (h n start : ℕ) : Code where
  pack P := Entry.total (fun i => (lane P h n (start+i*n)).power 2) n
  poly := (Code.sq h n start).poly
  models P := Models.total n (fun i _ => (lane_ok h n (start+i*n) P).power 2)

end T22.Labelled.Seal.Marked.Rapid
