import T22.ForceHoleModel

/-! The pole is a label on the same unit sphere. No force or energy
is imposed there. The two diagonal shares add up to half the trace. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.ForceHole
open Finset Force
open Rank (pairs pairs_add pairs_scale split_sum)

abbrev Extra := Unit ⊕ Label
def pt (Y : Config) (p : V) : Extra → V := Sum.elim (fun _ => p) Y
def flag : Extra → Bool := Sum.elim (fun _ => true) (fun _ => false)
def dot (Y : Config) (p : V) (i : Label) := ⟪p,Y i⟫

theorem sum_extra (f : Extra → ℝ) :
    ∑ a, f a = f (.inl ()) + ∑ i : Label, f (.inr i) := by
  simp [Fintype.sum_sum_type]

theorem unit_extra {Y : Config} {p : V} (hy : admissible Y) (hp : ‖p‖ = 1) :
    ∀ a : Extra, ‖pt Y p a‖ = 1
  | .inl _ => hp
  | .inr i => hy.2 i

theorem rotate {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ι → κ → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

def spread (f : Label → ℝ) (i j : Label) := (f i+f j)/21

theorem spread_eq (f : Label → ℝ) : pairs (spread f) = ∑ i, f i :=
  have h := split_sum (spread f) (fun i j => by rw [spread,spread,add_comm])
  have h' : (∑ i : Label, ∑ j : Label, spread f i j) =
      (22 * (∑ i, f i) + 22 * (∑ i, f i))/21 := by
    simp [spread,← sum_div,sum_add_distrib,Label,← mul_sum]
  have h'' : (∑ i, spread f i i) = ((∑ i, f i) + ∑ i, f i)/21 := by
    simp only [spread,← sum_div,sum_add_distrib]
  by linarith only [h,h',h'']

def zz (a b : Bool) (x : ℝ) :=
  ∑ n : Fin 16, M a b n * Rank.Zonal.P (n.val+1) x

def diag (a : Bool) := ∑ n : Fin 16, M a a n

theorem zz_diag (a : Bool) : zz a a 1 = diag a := by simp [zz,diag,Rank.Zonal.P_one]
theorem zz_comm (a b : Bool) (x : ℝ) : zz a b x = zz b a x := by simp [zz,M,mul_comm]
theorem line (a b : Bool) (x : ℝ) : Z a b x = zz a b x + (diag a + diag b)/44 := by
  simp only [Z,zz,diag,← sum_add_distrib,sum_div]

theorem zone_positive {Y : Config} {p : V} (hy : admissible Y) (hp : ‖p‖ = 1) :
    0 ≤ ∑ a : Extra, ∑ b : Extra, zz (flag a) (flag b) ⟪pt Y p a, pt Y p b⟫ :=
  have h (n : Fin 16) (r : Fin 3) : 0 ≤ ∑ a : Extra, ∑ b : Extra,
      col (flag a) n r * col (flag b) n r * Rank.Zonal.P (n.val+1) ⟪pt Y p a, pt Y p b⟫ := by
    simpa [Matrix.vecMulVec] using! Rank.Zonal.projection
      (Matrix.posSemidef_vecMulVec_self_star (fun i => col (flag i) n r)) (unit_extra hy hp) (n.val+1)
  by
    simp only [zz,M,sum_mul]
    exact (sum_nonneg (s := (univ : Finset (Fin 16))) fun n _ =>
      (sum_nonneg fun r _ => h n r).trans_eq (rotate _).symm).trans_eq (rotate _).symm

def colPair (Y : Config) (p : V) (i j : Label) :=
  Z false false (gram Y i j) + spread (fun k => Z true false (dot Y p k)) i j

theorem col_pos {Y : Config} {p : V} (hy : admissible Y) (hp : ‖p‖ = 1) :
    0 ≤ pairs (colPair Y p) :=
  let f := fun i j => zz false false (gram Y i j)
  have hs (i j : Label) : f i j = f j i := by simp only [f, gram_symm Y i j]
  have hz : 0 ≤ diag true + 2*(∑ i, zz true false (dot Y p i)) +
      (22 * diag false + 2*pairs f) :=
    have h₀ := zone_positive hy hp
    have h₁ : (∑ i : Label, ∑ j : Label, f i j) = 22 * diag false + 2*pairs f :=
      by simp [split_sum f hs, f, gram_one hy, zz_diag,Label]
    by
      simp only [sum_extra,pt,flag,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,
        real_inner_self_eq_norm_sq p,hp,one_pow,zz_diag,zz_comm false true,real_inner_comm p _] at h₀
      dsimp only [f,gram] at h₁
      dsimp only [dot,f,gram]
      linarith only [h₀,h₁]
  by
    unfold colPair
    rw [pairs_add,spread_eq]
    simp only [line,pairs_add,sum_add_distrib,pairs_const,sum_const,
      card_univ,show Fintype.card Label = 22 by decide,nsmul_eq_mul,Nat.cast_ofNat]
    dsimp only [f] at hz
    linarith only [hz]

end T22.ForceHole
