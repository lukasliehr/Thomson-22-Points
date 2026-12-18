import T22.RankTriples
import CAP.Schema.ThreePoint.Sphere
import T22.RankFeatures

/-! Circle kernels of arbitrary order at each tangent frame, and the
rooted-square decomposition for labelled three-point certificates. -/
noncomputable section
namespace T22.Rank.TripleSum
open Finset CAP.ThreePoint
open scoped RealInnerProductSpace


def gram (Y : Config) (i j : Label) := ⟪Y i,Y j⟫
open Zonal

theorem Q_frame {Y : Config} (ha : admissible Y) (i : I) :
    ∃ w : I → ℂ, ∀ m : ℕ, ∀ j k : I,
      Q m (gram Y i j) (gram Y i k) (gram Y j k) =
        (w j ^ m).re * (w k ^ m).re + (w j ^ m).im * (w k ^ m).im := by
  obtain ⟨p, q, hpq⟩ := frame_coords (Y i) (ha.2 i)
  let w : I → ℂ := fun j => ⟨p (Y j), q (Y j)⟩
  have hs (j : I) : Complex.normSq (w j) = 1 - gram Y i j ^ 2 := by
    have h := hpq (Y j) (Y j)
    simp only [real_inner_self_eq_norm_sq, ha.2, one_pow] at h
    simp only [w, Complex.normSq_mk, gram, sq]
    linarith [h]
  refine ⟨w, fun m j k => ?_⟩
  have hreal : (w j * (starRingEnd ℂ) (w k)).re =
      gram Y j k - gram Y i j * gram Y i k := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, gram, hpq (Y j) (Y k)]
    simp only [w, gram]
    ring
  have hnorm : Complex.normSq (w j * (starRingEnd ℂ) (w k)) =
      (1 - gram Y i j ^ 2) * (1 - gram Y i k ^ 2) := by
    rw [map_mul, Complex.normSq_conj, hs, hs]
  rw [Q_eq_re _ hreal hnorm m, mul_pow, ← map_pow,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]

theorem Q_nonneg {Y : Config} (ha : admissible Y) (i : I) (m : ℕ) (a : I → ℝ) :
    0 ≤ ∑ j, ∑ k, a j * a k * Q m (gram Y i j) (gram Y i k) (gram Y j k) := by
  obtain ⟨w, hw⟩ := Q_frame ha i
  have nonneg := add_nonneg (sq_nonneg (∑ j, a j * (w j ^ m).re))
    (sq_nonneg (∑ j, a j * (w j ^ m).im))
  simp only [sq, sum_mul_sum, ← sum_add_distrib] at nonneg
  exact nonneg.trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
    rw [hw]
    ring)

def rootPair (S : Triple) (i j : I) :=
  S i j j + S i i j + S i j i + S j i i + S j j i + S j i j

def rootMixed (S : Triple) (i j k : I) :=
  S i j k + S i k j + S j i k + S j k i + S k i j + S k j i

def rootConst (S : Triple) := ∑ i, S i i i

theorem split_pair (f : Pairs) :
    (∑ i, ∑ j, if i ≠ j then f i j else 0) =
      pairs (fun i j => f i j + f j i) := by
  have h (i j : I) : (if i ≠ j then f i j else 0) =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with e | e | e
    · simp [e, e.ne, e.asymm]
    · simp [e]
    · simp [e, e.ne', e.asymm]
  rw [pairs_add, pairs, pairs]
  simp only [h, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem split_triple (S : Triple) :
    (sum3 fun i j k => if Distinct3 i j k then S i j k else 0) =
      triples (rootMixed S) := by
  let s : Triple := fun i j k => S k i j + S k j i
  let f : Pairs := fun i j => ∑ k, if i ≠ k ∧ j ≠ k then S k i j else 0
  have h1 : (sum3 fun i j k => if Distinct3 i j k then S i j k else 0) =
      ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    rw [← sum3_perm312 fun i j k => if Distinct3 i j k then S i j k else 0]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [Distinct3, hij]
    · simp [Distinct3, hij, f, eq_comm]
  have h2 : (fun i j => f i j + f j i) = shareSum s := by
    funext i j
    simp only [f, shareSum, ← sum_add_distrib, s, and_comm]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [h1, split_pair, h2, share_identity]
  exact congrArg triples (funext fun i => funext fun j => funext fun k => by
    simp only [s, shares, rootMixed, add_comm, add_left_comm])

theorem root_identity (S : Triple) :
    rootConst S + pairs (rootPair S) + triples (rootMixed S) = sum3 S := by
  rw [sum3_split, split_triple, split_pair, split_pair, split_pair]
  unfold rootConst rootPair
  simp only [pairs_add]
  ring

structure Roots where
  count : ℕ
  rank : ℕ
  amp : I → Fin count → Fin rank → I → ℝ

def Roots.S (A : Roots) (Y : Config) (i j k : I) : ℝ :=
  ∑ m, ∑ r, A.amp i m r j * A.amp i m r k * Q (m.val+1) (gram Y i j) (gram Y i k) (gram Y j k)

theorem Roots.pos (A : Roots) {Y : Config} (ha : admissible Y) :
    0 ≤ rootConst (A.S Y) + pairs (rootPair (A.S Y)) + triples (rootMixed (A.S Y)) := by
  rw [root_identity]
  refine sum_nonneg fun i _ => ?_
  unfold Roots.S
  rw [rotate_sum]
  refine sum_nonneg fun m _ => ?_
  rw [rotate_sum]
  exact sum_nonneg fun r _ => Q_nonneg ha i (m.val+1) (A.amp i m r)

end T22.Rank.TripleSum

