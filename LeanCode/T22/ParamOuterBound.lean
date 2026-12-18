import T22.ParamChordCost

/-! Charge the two lengths of a nonedge once for every edge routing
to that pair of opposite vertices, then apply the scalar test. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open Rank Rank.Labels Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

theorem subsidy_eq (p : Plan) (q : ℕ) (i j : Label) (t : ℝ) :
    p.subsidy q i j t =
      Chart.plus t * routedNorm p.a q p i j + Chart.minus t * routedNorm p.b q p i j := by
  unfold routedNorm Plan.subsidy
  rw [← pairs_scale,← pairs_scale,← pairs_add]
  apply pairs_congr
  intro k l _
  unfold Plan.routed
  split_ifs <;> simp [toll,mul_comm]

theorem Table.Correct.outer {T : Table} {q : ℕ} {p : Plan}
    (h : T.Correct q p) : Outer q p := by
  intro i j hij he z hz t ht
  have ha := h.floor i j hij he z hz
  have hb := local_bound hz.1 (h.rows i j hij he z hz) ht
  have hh := h.routes i j hij he
  have hu := mul_le_mul_of_nonneg_left hh.1 (show 0 ≤ Chart.plus t from Real.sqrt_nonneg _)
  have hv := mul_le_mul_of_nonneg_left hh.2 (show 0 ≤ Chart.minus t from Real.sqrt_nonneg _)
  rw [subsidy_eq,chargeAt,kernel]
  linarith only [ha,hb,hu,hv]

abbrev Ray := Label → Label → Fin 3 → ℤ
abbrev Norms := Label → Label → ℕ

def Matches (q : ℕ) (f : Label → Label → V) (u : Ray) : Prop :=
  ∀ i j, i < j → edge q i j = true → ∀ k, f i j k = 2*(u i j k:ℝ)/2^30

def covers (q : ℕ) (u : Ray) (n : Norms) : Prop :=
  ∀ i j, i < j → edge q i j = true →
    u i j 0 ^ 2 + u i j 1 ^ 2 + u i j 2 ^ 2 ≤ (n i j:ℤ)^2

def sumTo (q : ℕ) (p : Plan) (n : Norms) (i j : Label) : ℕ :=
  pairs fun k l => if edge q k l = true ∧ p.fst k l = i ∧ p.snd k l = j then n k l else 0

def enough (q : ℕ) (p : Plan) (n A : Norms) : Prop :=
  ∀ i j, i < j → edge q i j = false → sumTo q p n i j ≤ A i j

theorem norm_le {v : V} {u : Fin 3 → ℤ} {n : ℕ}
    (hv : ∀ k, v k = 2*(u k:ℝ)/2^30) (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ (n:ℤ)^2) :
    ‖v‖ ≤ 2*(n:ℝ)/2^30 := by
  have hh := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_add,Int.cast_pow,Int.cast_natCast] at hh
  refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq,inner_xyz,hv,hv,hv]
  linarith only [hh]

theorem routed_le {q : ℕ} {p : Plan} {f : Label → Label → V} {u : Ray} {n : Norms}
    (hf : Matches q f u) (hn : covers q u n) (i j : Label) :
    routedNorm f q p i j ≤ 2*sumTo q p n i j / 2^30 := by
  let g := fun k l => if edge q k l = true ∧ p.fst k l = i ∧ p.snd k l = j then n k l else 0
  have eq : (sumTo q p n i j:ℝ) = pairs (fun k l => (g k l:ℝ)) := by
    simp only [sumTo,pairs,g,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [eq, mul_div_right_comm,← pairs_scale]
  apply pairs_mono
  intro k l e
  unfold g
  split_ifs with h
  · simpa only [div_mul_eq_mul_div] using norm_le (hf k l e h.1) (hn k l e h.1)
  · simp

theorem routes_of_int {T : Table} {q : ℕ} {p : Plan} {u v : Ray} {a b : Norms}
    (h₀ : Matches q p.a u) (h₁ : Matches q p.b v) (h₂ : covers q u a) (h₃ : covers q v b)
    (h₄ : enough q p a T.A) (h₅ : enough q p b T.B) :
    ∀ i j, i < j → edge q i j = false →
      routedNorm p.a q p i j ≤ 2*T.A i j / 2^30 ∧
      routedNorm p.b q p i j ≤ 2*T.B i j / 2^30 := by
  intro i j e f
  have ha : (sumTo q p a i j:ℝ) ≤ T.A i j := Nat.cast_le.mpr (h₄ i j e f)
  have hb : (sumTo q p b i j:ℝ) ≤ T.B i j := Nat.cast_le.mpr (h₅ i j e f)
  constructor
  · exact (routed_le h₀ h₂ i j).trans (by linarith only [ha])
  · exact (routed_le h₁ h₃ i j).trans (by linarith only [hb])

end T22.Price.Chart.Nonedge
#print axioms T22.Price.Chart.Nonedge.Table.Correct.outer
#print axioms T22.Price.Chart.Nonedge.routes_of_int
