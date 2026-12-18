import T22.LocalStrongReplay
import T22.LocalStrongSound

/-! Regroup the 61 packed rows into the seven harmonic blocks. -/
namespace T22.Strong
open Rank Packed.Fast Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev BlockIndex := (k : Fin 7) × Fin (angular.width k)

def address (x : BlockIndex) := angular.offset x.1 + x.2.val

theorem index_fit : ∀ x, address x < 61 := by decide +kernel

def linear (x : BlockIndex) : Fin 61 := ⟨address x,index_fit x⟩

set_option maxHeartbeats 2000000 in
theorem once : ∀ i j, linear i = linear j → i = j := by decide +kernel

theorem hits : ∀ i, ∃ j, linear j = i := by decide +kernel

theorem order_at : ∀ j, order (linear j) = j.1.val + 1 := by decide +kernel

theorem split61 (f : Fin 61 → ℝ) :
    ∑ k, f k = ∑ k : Fin 7, ∑ i : Fin (angular.width k), f (linear ⟨k,i⟩) :=
  let e : BlockIndex ≃ Fin 61 := Equiv.ofBijective linear ⟨fun _ _ => once _ _, hits⟩
  (Equiv.sum_comp e f).symm.trans (Fintype.sum_sigma _)

theorem regroup (L : Leaf) (Y : Config) (i j : Label) :
    L.Z Y i j = Rank.charge (angular.factors L.factors) Y i j :=
  let F := angular.factors L.factors
  have e (k : Fin 7) (r : Fin (angular.width k)) (i : Label) :
      (F.row k r i : ℝ) = L.factor (linear ⟨k,r⟩) i := by
    simp only [F,Bank.factors, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      Leaf.factor,unpackF,linear,address,Nat.add_eq,Nat.mul_eq]
  calc
    _ = ∑ k : Fin 7, ∑ r : Fin (angular.width k),
        L.factor (linear ⟨k,r⟩) i * L.factor (linear ⟨k,r⟩) j *
          Rank.leg (order (linear ⟨k,r⟩)) ⟪Y i,Y j⟫ :=
          split61 (fun k => L.factor k i * L.factor k j * Rank.leg (order k) ⟪Y i,Y j⟫)
    _ = ∑ k, (Rank.gram F k i j:ℝ) * Rank.leg (k.val+1) ⟪Y i,Y j⟫ := by
      simp only [Rank.gram, Int.cast_sum, Int.cast_mul, sum_mul, ← e, order_at]
      rfl
    _ = _ := rfl

end
end T22.Strong
