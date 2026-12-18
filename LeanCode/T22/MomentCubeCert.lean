import T22.MomentCubeBase

/-! Verify a small common column once. The bias in the stored Bernstein
form can be much smaller than either homogeneous intermediate, because
the original polynomial's two unsigned parts are subtracted first. -/
noncomputable section
namespace T22.Moment.Cube
open CAP CAP.Bernstein

def proves (a : Tile) (data : ℕ) :=
  dataOk params data && Nat.ble a.cap params.A &&
    Nat.blt a.word (Nat.shiftLeft 1 (168*1728)) &&
    Nat.beq (Nat.land a.word (Nat.mul (2^167) (ones 168 1728))) 0 &&
    UniPos.geTest 168 1728 (Nat.mul (Nat.mul 2 a.cap) (binomJ params)) a.word &&
    Nat.beq (Nat.add a.word (rootN params data))
      (Nat.add (rootP params data) (Nat.mul a.cap (binomJ params)))

theorem data_eq (d : ℕ) (x y z : ℝ) :
    Phi 12 (hwω 11 (subU params (u x y z) (atPoint x y z))
             (subV params (u x y z) (atPoint x y z))) (slot 168 d) -
    Phi 12 (hwω 11 (subU params (u x y z) (atPoint x y z))
             (subV params (u x y z) (atPoint x y z))) (fun _ => 2^59) =
      pEval params d x y z :=
  have e0 : subV params (u x y z) (atPoint x y z) 0 = x := by
    norm_num [subV,params,u,atPoint]; ring
  have e1 : subV params (u x y z) (atPoint x y z) 1 = y := by
    norm_num [subV,params,u,atPoint]; ring
  have e2 : subV params (u x y z) (atPoint x y z) 2 = z := by
    norm_num [subV,params,u,atPoint]; ring
  (Phi_data params d _ _).trans (by
    simp only [pEval,e0,e1,e2]
    simp [hw,subU,params,u,mul_assoc])

theorem check_eval {a : Tile} {d : ℕ} (h : proves a d = true) (x y z : ℝ) :
    a.eval x y z (pEval params d x y z) := by
  simp only [proves,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,hA⟩,hw⟩,hh⟩,hc⟩,he⟩ := h
  exact
    have bound : rootBound params < 2^(params.V-1) :=
      lt_of_le_of_lt (Nat.le_add_right _ _) room
    let ⟨f,g,⟨hp,hf⟩,⟨hn,hg⟩,hφ⟩ :=
      root_rep params d (by decide) (by decide) (by decide) (by decide) hd bound
    let v := slot 168 a.word
    have hv : a.word = packSum 168 1728 v :=
      (packSum_slot 168 1728 a.word (by simpa only [Nat.one_shiftLeft] using!
        (show a.word < 1 <<< (168*1728) from hw))).symm
    have top : ∀ i < 1728, v i < 2^167 :=
      slots_lt_of_and_hi 168 167 1728 v (by decide) (fun i _ => slot_lt _ _ _)
        (by rw [← hv,← ones_eq _ _ (by decide),show (2:ℕ)^168-2^167 = 2^167 by decide];exact hh)
    have stop (i : ℕ) (_ : i < 1728) : 2*a.cap*cJ 11 i < 2^167 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA) (cJ_le 11 i)).trans_lt
        (lt_of_le_of_lt (Nat.le_add_left _ _) room)
    have hv' : ∀ i < 1728, v i ≤ 2*a.cap*cJ 11 i :=
      UniPos.geTest_sound 168 1728 (fun i => 2*a.cap*cJ 11 i) v (by decide) stop top
        (by rw [packSum_mul,← binom_eq,← hv];exact hc)
    have heq : packSum 168 1728 (fun i => v i + g i) =
        packSum 168 1728 (fun i => f i + a.cap*cJ 11 i) :=
      by rw [packSum_add,packSum_add,packSum_mul,← binom_eq,← hv]; exact
        ((congrArg (a.word + ·) hn.symm).trans he).trans (congrArg (· + a.cap * binomJ params) hp)
    have key := packSum_injective 168 1728 _ _
      (fun i hi => (Nat.add_lt_add (top i hi) ((hg i hi).trans_lt bound)).trans_eq
        (by decide : (2:ℕ)^167 + 2^167 = 2^168))
      (fun i hi => (Nat.add_lt_add ((hf i hi).trans_lt bound)
        ((Nat.mul_le_mul_right (cJ 11 i) (by omega : a.cap ≤ 2*a.cap)).trans_lt (stop i hi))).trans_eq
          (by decide : (2:ℕ)^167 + 2^167 = 2^168)) heq
    have hx := Phi_congr 12 (weights x y z) key
    have hy : Phi 12 (weights x y z) f - Phi 12 (weights x y z) g = pEval params d x y z :=
      (hφ (u x y z) (atPoint x y z)).trans (data_eq d x y z)
    ⟨v,hv,hv',by rw [Phi_add,Phi_add,Phi_smul,total_one] at hx; linarith only [hx,hy]⟩

end T22.Moment.Cube
