import T22.ChartFitAccurate
import T22.LocalSevenRead

/-! Certified lower supports on all three types of face. In the rim
orientation the combination of three chart columns uses a total of
five interpolation allowances before division by four. -/
noncomputable section
namespace T22.Seven
open CAP.Enum Price.Chart Price.Chart.Fit Finset

private theorem mono {u v t : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {f g : Tape ℝ} (h : ∀ a b c, f a b c ≤ g a b c) :
    eval u v t f ≤ eval u v t g :=
  sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun c _ => mul_le_mul_of_nonneg_left (h a b c) (basis_nn ht c))
      (basis_nn hv b)) (basis_nn hu a)

private theorem on_cell {w d : Bool} {l : List Term} (hl : legal l = true)
    {i j k : ℕ} (hi : i < count w false) (hj : j < count false w) (hk : k < count false w)
    (ok : row d w l i = true) {u v t : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (weight d:ℝ) * 2^26 * value l (coord w false i u) (coord false w j v) (coord false w k t) ≤
      eval u v t (fun a b c => (amount d w i j k a b c:ℝ)) := by
  have hc := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ok j hj) k hk
  have hh (a b c : Fin 6) :=
    (Int.cast_le (R:=ℝ)).mpr (sign hl hi hj hk hc a b c)
  simp only [Int.cast_mul,Int.cast_natCast] at hh
  have hm := mono hu hv ht hh
  rw [eval_times,full_eval w i j k u v t l (legal_eq hl).1,eval_times] at hm
  have hd : (0:ℝ) < D := by exact_mod_cast (by decide : 0 < D)
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [show (2:ℝ)^26 = U by norm_num [U]]
  exact le_trans (le_of_eq (by ring)) hm

variable {t u v : ℝ}
private theorem opposite {w : Bool} {l : List Term} (hl : legal l = true)
    (ok : ∀ i < count w false, row false w l i = true)
    (ht : t ∈ box w false) (hu : u ∈ box false w) (hv : v ∈ box false w) :
    value l t u v ≤ Strong.angle t u v := by
  obtain ⟨i,hi,x,hx,rfl⟩ := cover w false ht
  obtain ⟨j,hj,y,hy,rfl⟩ := cover false w hu
  obtain ⟨k,hk,z,hz,rfl⟩ := cover false w hv
  have he := on_cell hl hi hj hk (ok i hi) hx hy hz
  simp only [amount,weight,Bool.false_eq_true,if_false,Int.cast_sub,Int.cast_ofNat,
    Nat.cast_one,one_mul,eval_sub,eval_const] at he
  have ha : -(1100:ℝ) ≤
      2^26 * Strong.angle (coord w false i x) (coord false w j y) (coord false w k z) -
      eval x y z (fun a b c => (tensor w i j k a b c 0:ℝ)) :=
    (abs_le.mp (accurate w i j k hi hj hk x y z hx hy hz 0)).1
  linarith only [he,ha]

theorem Hn_le (ht : t ∈ box false false) (hu : u ∈ box false false) (hv : v ∈ box false false) :
    Hn t u v ≤ Strong.angle t u v := opposite (w:=false) legalHn allHn ht hu hv

theorem Hr_le (ht : t ∈ box true false) (hu : u ∈ box false true) (hv : v ∈ box false true) :
    Hr t u v ≤ Strong.angle t u v := opposite (w:=true) legalHr allHr ht hu hv

theorem Hw_le (ht : t ∈ box true false) (hu : u ∈ box false true) (hv : v ∈ box false true) :
    Hw t u v ≤ Strong.angle v t u - (1/4)*Price.Chart.turn t u v := by
  obtain ⟨i,hi,x,hx,rfl⟩ := cover true false ht
  obtain ⟨j,hj,y,hy,rfl⟩ := cover false true hu
  obtain ⟨k,hk,z,hz,rfl⟩ := cover false true hv
  have he := on_cell legalHw hi hj hk (allHw i hi) hx hy hz
  simp only [amount,weight,if_true,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
    Nat.cast_ofNat,eval_sub,eval_const,eval_add,eval_times] at he
  let T := coord true false i x
  let U := coord false true j y
  let V := coord false true k z
  have h₀ : -(1100:ℝ) ≤ 2^26 * Strong.angle T U V -
      eval x y z (fun a b c => (tensor true i j k a b c 0:ℝ)) :=
    (abs_le.mp (accurate true i j k hi hj hk x y z hx hy hz 0)).1
  have h₁ : 2^26 * Strong.angle U V T -
      eval x y z (fun a b c => (tensor true i j k a b c 1:ℝ)) ≤ 1100 :=
    (abs_le.mp (accurate true i j k hi hj hk x y z hx hy hz 1)).2
  have h₂ : -(1100:ℝ) ≤ 2^26 * Strong.angle V T U -
      eval x y z (fun a b c => (tensor true i j k a b c 2:ℝ)) :=
    (abs_le.mp (accurate true i j k hi hj hk x y z hx hy hz 2)).1
  have swap : Strong.angle U T V = Strong.angle U V T := by simp only [Strong.angle,mul_comm]
  change value Data.Hw T U V ≤ Strong.angle V T U - (1/4)*Price.Chart.turn T U V
  rw [Price.Chart.turn,swap]
  dsimp only [T,U,V] at h₀ h₁ h₂ ⊢
  linarith only [he,h₀,h₁,h₂]

end T22.Seven
#print axioms T22.Seven.Hn_le
#print axioms T22.Seven.Hr_le
#print axioms T22.Seven.Hw_le
