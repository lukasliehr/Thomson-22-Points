import T22.RankMarkedJoint

/-! The conditional four-point terms have fixed support and one
shared denominator. Evaluate their sparse shifts directly in the
separating integer and prove the associated coefficient ceiling. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Packed
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset Moment.MarkCharge
open CAP.Wsos (Params Bd ev kpt)
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def totalShift (P : Params) (n : ℕ) :=
  let e := Moment.MarkCharge.exp n
  P.W * (e.1 + P.k1 * e.2.1 + P.k2 * e.2.2)

theorem totalShift_eq (P : Params) (n : ℕ) :
    (2:ℤ) ^ totalShift P n = kpt P 0 ^ (Moment.MarkCharge.exp n).1 *
        kpt P 1 ^ (Moment.MarkCharge.exp n).2.1 * kpt P 2 ^ (Moment.MarkCharge.exp n).2.2 := by
  simp only [totalShift,mul_add,pow_add,← mul_assoc,pow_mul]
  rw [show kpt P 1 = ((2:ℤ)^P.W)^P.k1 from (pow_mul _ _ _),
      show kpt P 2 = ((2:ℤ)^P.W)^P.k2 from (pow_mul _ _ _)]
  rfl

theorem bounded_exp (n : ℕ) (hn : n < 35) :
    let e := Moment.MarkCharge.exp n
    e.1 + e.2.1 + e.2.2 ≤ 4 :=
  (show ∀ i : Fin 35, let e := Moment.MarkCharge.exp i.val
                      e.1 + e.2.1 + e.2.2 ≤ 4 from by decide +kernel) ⟨n,hn⟩

theorem bounded_signed (d w n : ℕ) :
    |signed d w n| ≤ ((2^d:ℕ):ℤ) := by
  have h : Nat.land (2^(d-1)-1) (CAP.slot d w n) < 2^d :=
    Nat.and_le_right.trans_lt (CAP.slot_lt d w n)
  have he : (↑(Nat.land (2^(d-1)-1) (CAP.slot d w n)) : ℤ) ≤ ((2^d:ℕ):ℤ) :=
    Int.ofNat_le.mpr h.le
  unfold signed
  dsimp only
  split <;> simpa only [abs_neg,Int.abs_natCast] using he

def column3 (P : Params) (w : ℕ) : Entry :=
  ⟨2^48,4,35*2^64,Digits.total (fun n => signed 64 w n * ((1 <<< totalShift P n:ℕ):ℤ)) 35⟩

theorem column3_ok (P : Params) (w : ℕ) :
    Models P (column3 P w) (poly3 w) := by
  let G : ℕ → CAP.Wsos.Poly := fun n =>
    let e := Moment.MarkCharge.exp n
    C (signed 64 w n) * X (0:Fin 3)^e.1 * X (1:Fin 3)^e.2.1 * X (2:Fin 3)^e.2.2
  refine ⟨by norm_num [column3],∑ n ∈ range 35,G n,?_,?_,?_⟩
  · have z := Bd.sum_le (range 35) G (2^64) 4
    rw [card_range] at z
    apply z
    intro n hn
    let e := Moment.MarkCharge.exp n
    have x := (Bd.X (0:Fin 3)).pow e.1
    have y := (Bd.X (1:Fin 3)).pow e.2.1
    have t := (Bd.X (2:Fin 3)).pow e.2.2
    have hv : e.1+e.2.1+e.2.2 ≤ 4 := bounded_exp n (mem_range.mp hn)
    exact ((((Bd.C (bounded_signed 64 w n)).mul x).mul y).mul t).mono (by simp) (by omega)
  · simp only [G,ev,column3,Digits.total_eq,map_sum,map_mul,map_pow,eval_C,eval_X,
      Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat,totalShift_eq,mul_assoc]
  · simp only [G,poly3,column3,liftZ,map_sum,map_mul,map_pow,map_C,map_X,Int.coe_castRingHom,
      Nat.cast_pow,Nat.cast_ofNat,mul_sum]
    exact sum_congr rfl fun n _ => by
      have h (x : ℝ) : (2:ℝ)^48 * (x/2^48) = x := by ring
      rw [← mul_assoc,← mul_assoc,← mul_assoc,← map_pow,← C_mul,h]

def grab (P : Params) (w : ℕ) := if Nat.beq w 0 then integer 0 else column3 P w

theorem grab_ok (P : Params) (w : ℕ) : Models P (grab P w) (poly3 w) := by
  unfold grab
  split
  case isTrue e =>
    rw [Nat.beq_eq.mp e]
    exact Models.zero.congr (by simp [poly3,signed_zero])
  case isFalse => exact column3_ok P w

end T22.Labelled.Seal.Marked.Packed
