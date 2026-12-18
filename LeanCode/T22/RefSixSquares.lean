import T22.RefSixCoefficients
import T22.RefSixBound

/-! Degree-four Gram expressions on six variables. Dense coefficient
arrays can be expanded with spread, in the increasing order of the
addresses of all degree-at-most-d monomials. A width-w digit has
bias 2^(w-1), before division by 2^e. -/
noncomputable section
namespace T22.Six
open Finset MvPolynomial Columns

def feature (d w e x : ℕ) : Poly := C (1 / (2:ℝ)^e) * liftZ (col d w x)

def dot (d w e n : ℕ) (a b : ℕ → ℕ) : Entry :=
  let B := 445*2^(w-1)
  ⟨4^e, d+d, n*(B*B), Digits.total (fun i => code d w (a i) * code d w (b i)) n⟩

def square (d w e n : ℕ) (a : ℕ → ℕ) : Entry := dot d w e n a a

theorem feature_model (d w e x : ℕ) (hd : d ≤ 2) (hw : 1 ≤ w) (hu : w ≤ 480) :
    Models params ⟨2^e,d,445*2^(w-1),code d w x⟩ (feature d w e x) :=
  have hc : (2:ℝ)^e * (1 / (2:ℝ)^e) = 1 :=
    mul_div_cancel₀ _ (by positivity : (2:ℝ)^e ≠ 0)
  ⟨by simp, col d w x, bd_sum 445 (fun _ hi => part_bd hd hw hi),
    col_num hd hu x, by simp only [feature,← mul_assoc,← C_mul,Nat.cast_pow,Nat.cast_ofNat,hc,map_one,one_mul]⟩

theorem dot_correct (d w e n : ℕ) (a b : ℕ → ℕ)
    (hd : d ≤ 2) (hw : 1 ≤ w) (hw' : w ≤ 480) :
    Models params (dot d w e n a b)
      (∑ i ∈ range n, feature d w e (a i) * feature d w e (b i)) :=
  let t := fun i => col d w (a i) * col d w (b i)
  have bnd (x : ℕ) : Bd (col d w x) (445*2^(w-1)) d :=
    bd_sum 445 fun i hi => part_bd hd hw hi
  have hval : ev params (∑ i ∈ range n, t i) = (dot d w e n a b).num :=
    by simp only [dot,t,map_sum,map_mul,col_num hd hw',Digits.total_eq]
  have hs : (4:ℝ)^e * ((1/2^e) * (1/2^e)) = 1 :=
    by rw [div_mul_div_comm,← mul_pow,show (2:ℝ)*2=4 by norm_num,one_mul,mul_div_cancel₀ _ (by positivity)]
  have term (i : ℕ) :
      liftZ (t i) = C ((↑(4^e:ℕ)):ℝ) * (feature d w e (a i) * feature d w e (b i)) :=
    by dsimp only [t]
       rw [map_mul,feature,feature,mul_mul_mul_comm (C (1/(2:ℝ)^e)),← mul_assoc,← C_mul,← C_mul,
        Nat.cast_pow,Nat.cast_ofNat,hs,map_one,one_mul]
  ⟨by simp [dot], ∑ i ∈ range n, t i,bd_sum n (fun i _ => (bnd _).mul (bnd _)),hval,
   by rw [map_sum,mul_sum]; exact sum_congr rfl fun i _ => term i⟩

theorem square_correct (d w e n : ℕ) (c : ℕ → ℕ)
    (hd : d ≤ 2) (hw : 1 ≤ w) (hw' : w ≤ 480) :
    ∃ F : Poly, Models params (square d w e n c) F ∧ ∀ x : Vector6, 0 ≤ eval x F :=
  ⟨_,dot_correct d w e n c c hd hw hw',fun x =>
    by rw [map_sum]
       exact sum_nonneg fun i _ => (mul_self_nonneg (eval x (feature d w e (c i)))).trans_eq
         (map_mul (eval x) _ _).symm⟩

end T22.Six
