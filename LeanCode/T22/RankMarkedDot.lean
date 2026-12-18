import T22.RankMarkedCompactCore

/-! An angular coefficient block has a single known denominator.
Read the positive and negative terms in shifted rows, postponing
the signed subtraction until the entire block has been evaluated. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Packed
open T22.Labelled.Kronecker Entry MvPolynomial Finset
open CAP.Wsos (Params Bd ev kpt)
set_option maxHeartbeats 350000

def totalN (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 (fun i acc => Nat.add acc (f i))
theorem totalN_eq (f : ℕ → ℕ) : ∀ n, totalN f n = ∑ i ∈ range n, f i
  | 0 => (sum_range_zero _).symm
  | n+1 => (congrArg (· + f n) (totalN_eq f n)).trans (sum_range_succ _ _).symm

def pos (r s : Fast.Row) :=
  Nat.add (CAP.slot 112 (Nat.mul r.fw s.rv) 105) (Nat.shiftLeft 106 94)
def neg (r s : Fast.Row) := Nat.shiftLeft (Nat.add r.mass s.mass) 47

private theorem dot_num (a b c : ℕ) :
    (a:ℤ) + 106*2^94 - 2^47*((b:ℤ)+c) =
      ((a+(106 <<< 94):ℕ):ℤ) - ((b+c : ℕ) <<< 47:ℕ) := by
  simp only [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem dot_eq (r s : Fast.Row) :
    Fast.dot r s = (pos r s:ℤ) - neg r s :=
  dot_num (CAP.slot 112 (r.fw*s.rv) 105) r.mass s.mass

theorem mass {r : Fast.Row} (hr : Row.Facts r) : r.mass ≤ 106*2^48 := by
  rw [hr.total]
  exact (sum_le_sum fun i h => (hr.cells i (mem_range.mp h)).le).trans_eq
    (by simp [sum_const,nsmul_eq_mul])

theorem dot_small {r s : Fast.Row} (hr : Row.Facts r) (hs : Row.Facts s) :
    |Fast.dot r s| ≤ ((2^113:ℕ):ℤ) := by
  have hv := CAP.slot_lt 112 (r.fw*s.rv) 105
  have a := mass hr
  have b := mass hs
  unfold Fast.dot
  rw [abs_le]
  constructor <;> omega

def stride (P : Params) : Fin 3 → ℕ :=
  ![P.W,Nat.mul P.W P.k1,Nat.mul P.W P.k2]

theorem stride_spec (P : Params) (x : Fin 3) : kpt P x = 2^stride P x := by
  fin_cases x <;> rfl

def pack (P : Params) (x y : Fin 3) (f : ℕ → ℕ → ℕ) (n m : ℕ) :=
  totalN (fun i => (totalN (fun j => f i j <<< (stride P y*j)) m) <<< (stride P x*i)) n

theorem pack_eq (P : Params) (x y : Fin 3) (f : ℕ → ℕ → ℕ) (n m : ℕ) :
    (pack P x y f n m:ℤ) = ∑ i ∈ range n, ∑ j ∈ range m,
      (f i j:ℤ) * (kpt P x)^i * (kpt P y)^j := by
  simp only [pack,totalN_eq,Nat.shiftLeft_eq, Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,stride_spec,pow_mul,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _

def term (P : Params) (x y : Fin 3) (r s : ℕ → Fast.Row) (n m : ℕ) : Entry :=
  let a := pack P x y (fun i j => pos (r i) (s j)) n m
  let b := pack P x y (fun i j => neg (r i) (s j)) n m
  ⟨4^39,(n-1)+(m-1),n*(m*2^113),(a:ℤ)-b⟩

theorem term_model (P : Params) (x y : Fin 3) (r s : ℕ → Fast.Row) (n m : ℕ)
    (hr : ∀ i, Row.Facts (r i)) (hs : ∀ j, Row.Facts (s j)) :
    Models P (term P x y r s n m)
      (∑ i ∈ range n, ∑ j ∈ range m, C ((Fast.dot (r i) (s j):ℝ)/4^39) * X x ^ i * X y ^ j) := by
  let F : CAP.Wsos.Poly :=
    ∑ i ∈ range n, ∑ j ∈ range m, C (Fast.dot (r i) (s j)) * X x^i * X y^j
  refine ⟨by norm_num [term], F, ?_, ?_, ?_⟩
  · change Bd F (n*(m*2^113)) ((n-1)+(m-1))
    unfold F
    have z := Bd.sum_le (range n) (fun i =>
      ∑ j ∈ range m, C (Fast.dot (r i) (s j)) * X x^i * X y^j) (m*2^113) ((n-1)+(m-1))
    rw [card_range] at z
    apply z
    intro i hi
    have z' := Bd.sum_le (range m) (fun j => C (Fast.dot (r i) (s j)) * X x^i * X y^j)
      (2^113) ((n-1)+(m-1))
    rw [card_range] at z'
    apply z'
    intro j hj
    have a := Bd.C (dot_small (hr i) (hs j))
    have b := (Bd.X x).pow i
    have c := (Bd.X y).pow j
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    exact ((a.mul b).mul c).mono (by simp) (by omega)
  · simp only [F,term,pack_eq,map_sum,map_mul,ev,eval_C,eval_X,map_pow,dot_eq,
      sum_sub_distrib,sub_mul]
  · simp only [F,term,liftZ,map_sum,map_mul,map_C,map_X,Int.coe_castRingHom,map_pow,
      Nat.cast_pow,Nat.cast_ofNat,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      have hn (q : ℝ) : (4:ℝ)^39 * (q/4^39) = q := by ring
      rw [← mul_assoc,← mul_assoc,← map_pow,← C_mul,hn]

end T22.Labelled.Seal.Marked.Packed
