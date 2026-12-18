import CAP.Subdivision.BernSound

/-! # Raw affine substitution for C06

This uses the three `desc_stage` identities of Lean4CAP before
Bernstein homogenization. In this form the resulting arrays represent
unit-cube monomials and can be combined with the force shifts.
-/
namespace T22.ForcePlain.Move
open CAP CAP.Bernstein Finset
noncomputable section

def xyz (x y z : ℝ) (a : ℕ) := if a = 0 then x else if a = 1 then y else z

private theorem hw_thousand (n e : ℕ) (he : e ≤ n) (v : ℝ) :
    hw n ((1000:ℝ)) v e = ((1000:ℝ))^n * (v/1000)^e := by
  exact (congrArg (fun a => hw n ((1000:ℝ)) a e)
    (show v = (1000:ℝ) * (v/1000) by ring)).trans
      (hw_scale n e he ((1000:ℝ)) (v/1000))

private theorem affine_eval (P : Params) (X : ℕ) (U V : ℕ → ℝ)
    (a b c : ℝ) (h₁ : U 0 = 1000) (h₂ : U 1 = 1000) (h₃ : U 2 = 1000)
    (ha : V 0 = a) (hb : V 1 = b) (hc : V 2 = c) :
    Phi (P.n+1) (hwω P.n U V) (slot P.V X) -
      Phi (P.n+1) (hwω P.n U V) (fun _ => 2^(P.aH-1)) =
    (1000:ℝ)^(3*P.n) * pEval P X (a/1000) (b/1000) (c/1000) := by
  simp only [Phi_data, pEval, mul_sum, h₁, h₂, h₃, ha, hb, hc]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [hw_thousand P.n i (Nat.lt_succ_iff.mp (mem_range.mp hi)),
    hw_thousand P.n j (Nat.lt_succ_iff.mp (mem_range.mp hj)),
    hw_thousand P.n k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [Nat.mul_comm 3 P.n,pow_mul]
  ring

private theorem relax {v n x b c : ℕ} {f : ℕ → ℕ} (h : Rep v n x f b)
    (he : b ≤ c) : Rep v n x f c :=
  ⟨h.1, fun e he' => (h.2 e he').trans he⟩

theorem desc_stage3 (P : Params) (X : ℕ) (hV : 1 ≤ P.V)
    (h₁ : P.q1 = 1000) (h₂ : P.q2 = 1000) (h₃ : P.q3 = 1000)
    (hd : dataOk P X = true) (hb : rootBound P < 2^(P.V-1)) :
    ∃ f g : ℕ → ℕ, Rep P.V P.n (root P X).1 f (rootBound P) ∧
      Rep P.V P.n (root P X).2 g (rootBound P) ∧
      ∀ x y z : ℝ, Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz x y z)) f -
        Phi (P.n+1) (hwω P.n (fun _ => 1) (xyz x y z)) g =
      (1000:ℝ)^(3*P.n)*pEval P X (((P.c1:ℝ) + P.w1*x-P.o1)/1000)
        (((P.c2:ℝ) + P.w2*y-P.o2)/1000) (((P.c3:ℝ) + P.w3*z-P.o3)/1000) := by
  have hq1 : 1 ≤ P.q1 := h₁.symm ▸ (by decide : 1 ≤ (1000:ℕ))
  have hq2 : 1 ≤ P.q2 := h₂.symm ▸ (by decide : 1 ≤ (1000:ℕ))
  have hq3 : 1 ≤ P.q3 := h₃.symm ▸ (by decide : 1 ≤ (1000:ℕ))
  obtain ⟨d0P, d0N⟩ := data_rep P X hV hd
  -- The three stage bounds from Lean4CAP's root_rep.
  have g1 := gsum_pos (P.c1 + P.w1 + P.o1) P.q1 P.n hq1
  have g2 := gsum_pos (P.c2 + P.w2 + P.o2) P.q2 P.n hq2
  have g3 := gsum_pos (P.c3 + P.w3 + P.o3) P.q3 P.n hq3
  have hp : 1 ≤ 2 ^ (P.n + 1) := Nat.one_le_two_pow
  have hR : rootBound P
      = 2 ^ P.aH * (gsum (P.c1 + P.w1 + P.o1) P.q1 P.n).1 * (gsum (P.c2 + P.w2 + P.o2) P.q2 P.n).1
        * (gsum (P.c3 + P.w3 + P.o3) P.q3 P.n).1 * 2 ^ (P.n + 1) * 2 ^ (P.n + 1) * 2 ^ (P.n + 1) := by
    show ((1 <<< P.aH) * (gsum (P.c1 + P.w1 + P.o1) P.q1 P.n).1 * (gsum (P.c2 + P.w2 + P.o2) P.q2 P.n).1
        * (gsum (P.c3 + P.w3 + P.o3) P.q3 P.n).1) <<< (3 * (P.n + 1)) = _
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
    ring
  have hV2 : 2 ^ (P.V - 1) ≤ 2 ^ P.V := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hb' : rootBound P < 2 ^ P.V := lt_of_lt_of_le hb hV2
  rw [hR] at hb'
  have b5 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) hb'
  have b4 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) b5
  have b3 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp) b4
  have b2 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ g3) b3
  have b1 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ g2) b2
  have b0 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ g1) b1
  -- the stages
  have s1 := desc_stage P.V P.n 0 hV P.c1 P.w1 P.o1 P.q1
    (X, Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones P.V (cube P.n))) _ _ _ d0P d0N b0
  have s2 := desc_stage P.V P.n 1 hV P.c2 P.w2 P.o2 P.q2 _ _ _ _ s1.1 s1.2 b1
  have s3 := desc_stage P.V P.n 2 hV P.c3 P.w3 P.o3 P.q3 _ _ _ _ s2.1 s2.2 b2
  have he : 2^P.aH * (gsum (P.c1 + P.w1 + P.o1) P.q1 P.n).1 *
      (gsum (P.c2 + P.w2 + P.o2) P.q2 P.n).1 *
      (gsum (P.c3 + P.w3 + P.o3) P.q3 P.n).1 ≤ rootBound P :=
    (Nat.le_mul_of_pos_right _ hp).trans
      ((Nat.le_mul_of_pos_right _ hp).trans ((Nat.le_mul_of_pos_right _ hp).trans_eq hR.symm))
  rw [← (geom0 P).1, ← (geom0 P).2, ← (geom1 P).1, ← (geom1 P).2,
    ← (geom2 P).1, ← (geom2 P).2] at s3
  refine ⟨_, _, relax s3.1 he, relax s3.2 he, fun x y z => ?_⟩
  rw [Phi_actP P.n 2 (by decide), Phi_actP P.n 1 (by decide), Phi_actP P.n 0 (by decide)]
  apply affine_eval
  all_goals norm_num [updR,xyz,h₁,h₂,h₃]

end
end T22.ForcePlain.Move

