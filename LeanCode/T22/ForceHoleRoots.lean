import T22.ForceHoleZone

/-! For each charged root the extra pole enters as one more feature vector.
An ordinary triple and a triple through the pole are accounted for separately. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.ForceHole
open Finset Force CAP.ThreePoint Rank.Zonal
open Rank (pairs pairs_add pairs_scale split_sum)
open Rank.TripleSum (rootPair rootMixed rootConst root_identity triples)

theorem qpos {ι : Type} [Fintype ι] {Y : ι → V} (hy : ∀ i, ‖Y i‖ = 1)
    {x : V} (hx : ‖x‖ = 1) (m : ℕ) (a : ι → ℝ) :
    0 ≤ ∑ j, ∑ k, a j * a k * Q m ⟪x,Y j⟫ ⟪x,Y k⟫ ⟪Y j,Y k⟫ :=
  let ⟨p, q, hpq⟩ := frame_coords x hx
  let w : ι → ℂ := fun j => ⟨p (Y j), q (Y j)⟩
  have hs (j : ι) : Complex.normSq (w j) = 1 - ⟪x,Y j⟫ ^ 2 := by
    have h := hpq (Y j) (Y j)
    simp only [real_inner_self_eq_norm_sq, hy, one_pow] at h
    simp only [w, Complex.normSq_mk, sq]
    linarith [h]
  have hw (j k : ι) : Q m ⟪x,Y j⟫ ⟪x,Y k⟫ ⟪Y j,Y k⟫ =
        (w j ^ m).re * (w k ^ m).re + (w j ^ m).im * (w k ^ m).im :=
    have hr : (w j * (starRingEnd ℂ) (w k)).re =
        ⟪Y j,Y k⟫ - ⟪x,Y j⟫ * ⟪x,Y k⟫ := by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, hpq (Y j) (Y k)]
      simp only [w]
      ring
    have hn : Complex.normSq (w j * (starRingEnd ℂ) (w k)) =
        (1 - ⟪x,Y j⟫ ^ 2) * (1 - ⟪x,Y k⟫ ^ 2) := by
      rw [map_mul, Complex.normSq_conj, hs, hs]
    by rw [Q_eq_re _ hr hn m, mul_pow, ← map_pow,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  have nonneg := add_nonneg (sq_nonneg (∑ j, a j * (w j ^ m).re))
    (sq_nonneg (∑ j, a j * (w j ^ m).im))
  by
    simp only [sq, sum_mul_sum, ← sum_add_distrib] at nonneg
    exact nonneg.trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hw]; ring)

theorem kpos {ι : Type} [Fintype ι] {Y : ι → V} (hy : ∀ i, ‖Y i‖ = 1)
    {x : V} (hx : ‖x‖ = 1) (p : Bool) (f : ι → Bool) (a : ι → ℝ) :
    0 ≤ ∑ j, ∑ k, a j * a k * K p (f j) (f k) ⟪x,Y j⟫ ⟪x,Y k⟫ ⟪Y j,Y k⟫ :=
  have h (m : Fin (count p)) (r : Fin 14) :=
    qpos hy hx m (fun j => a j * amp p (f j) m r ⟪x,Y j⟫)
  by
    simp only [K,mul_sum]
    rw [rotate]
    refine sum_nonneg fun m _ => ?_
    rw [rotate]
    exact sum_nonneg fun r _ => by simpa only [mul_comm,mul_assoc,mul_left_comm] using h m r

def tri (Y : Config) (i j k : Label) : ℝ :=
  if i = j then 0 else if i = k then 0 else
    K false false false (gram Y i j) (gram Y i k) (gram Y j k)
def special (Y : Config) (p : V) (i j : Label) :=
  if i = j then 0 else
    K false true false (dot Y p i) (gram Y i j) (dot Y p j)
def atPole (Y : Config) (p : V) (i j : Label) :=
  K true false false (dot Y p i) (dot Y p j) (gram Y i j)
def diagonal (x : ℝ) := K false true true x x 1 + K true false false x x 1

theorem row_nonneg {Y : Config} {p : V} (hy : admissible Y) (hp : ‖p‖ = 1) (i : Label) :
    0 ≤ K false true true (dot Y p i) (dot Y p i) 1 +
      2 * (∑ j, special Y p i j) + ∑ j, ∑ k, tri Y i j k :=
  have h := kpos (unit_extra hy hp) (hy.2 i) false flag
    (Sum.elim (fun _ => 1) (fun j => if i = j then 0 else 1))
  by
    simp only [sum_extra,pt,flag,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,
      real_inner_self_eq_norm_sq p,hp,one_pow,real_inner_comm _ p,one_mul,mul_one,
      ite_mul,zero_mul,one_mul,gram,dot,tri,special,
      Kswap false false true] at h ⊢
    linarith only [h]

def roots (Y : Config) (p : V) (i j : Label) :=
  rootPair (tri Y) i j + 2 * atPole Y p i j + 2 * special Y p i j +
    2 * special Y p j i + spread (fun k => diagonal (dot Y p k)) i j

theorem roots_pos {Y : Config} {p : V} (hy : admissible Y) (hp : ‖p‖ = 1) :
    0 ≤ 0 + pairs (roots Y p) + triples (rootMixed (tri Y)) :=
  have hpole : 0 ≤ ∑ i, ∑ j, atPole Y p i j :=
    by simpa only [atPole,gram,dot,one_mul] using! kpos hy.2 hp true (fun _ => false) (fun _ => 1)
  have hs (i j : Label) : atPole Y p i j = atPole Y p j i := by
    rw [atPole,atPole,Kswap,gram_symm]
  have ha (i : Label) : atPole Y p i i = K true false false (dot Y p i) (dot Y p i) 1 :=
    by rw [atPole,gram_one hy]
  have h₁ := hpole.trans_eq (split_sum _ hs)
  have h₂ := sum_nonneg (s := univ) (fun i _ => row_nonneg hy hp i)
  have he : (∑ i, ∑ j, special Y p i j) =
      pairs (special Y p) + pairs (fun i j => special Y p j i) := by
    have he (i j) : (if i ≠ j then special Y p i j else 0) = special Y p i j :=
      by by_cases e : i = j <;> simp [e,special]
    simpa only [pairs_add,he] using! Rank.TripleSum.split_pair (special Y p)
  have hr : pairs (rootPair (tri Y)) + triples (rootMixed (tri Y)) = ∑ i, ∑ j, ∑ k, tri Y i j k :=
    by simpa only [rootConst, tri, if_true, sum_const_zero, zero_add, sum3] using root_identity (tri Y)
  by
    unfold roots
    simp only [pairs_add,pairs_scale,spread_eq,diagonal,sum_add_distrib,←mul_sum,ha] at h₁ h₂ ⊢
    linarith only [h₁,h₂,he,hr]

end T22.ForceHole
