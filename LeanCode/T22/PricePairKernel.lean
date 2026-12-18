import T22.PriceKernel

/-! Independent checks over the admissible pair states.
A marked edge cannot touch a degree-four vertex and has no lost neighbor. -/
noncomputable section
namespace T22.Price.Replay
open Rank Rank.Labels CAP CAP.Enum

def lane (p : Payload) (M : Fin 7 → ℕ) (i j : Label) (z : TypeKey) :=
  Lanes.check (get M i j) ((record p).cost i j z) (Lanes.shared z.index)

def testPair (q : ℕ) (p : Payload) (M : Fin 7 → ℕ) (i j : Label) :=
  let f := lane p M i j
  if edge q i j then
    allBelow (fun h => f ⟨true,2,h,false⟩) 3 &&
    (Nat.beq (degree q i) 4 || Nat.beq (degree q j) 4 || f ⟨true,2,0,true⟩)
  else
    let c := common q i j
    allBelow (fun h => f ⟨false,c,h,false⟩) (c+1)

theorem test_sound {q : ℕ} {p : Payload} {M : Fin 7 → ℕ} {i j : Label}
    (h : testPair q p M i j = true) :
    ∀ z : TypeKey, z.allowed q i j → lane p M i j z = true
  | ⟨true,c,k,w⟩, e =>
    have a : c = 2 := e.1.2.2.1 rfl
    have b : edge q i j = true := e.2.1.symm
    by
      rw [testPair, if_pos b] at h
      exact
        let ⟨t,u⟩ := Bool.and_eq_true_iff.mp h
        if hw : w = true then
          have h₁ := e.2.2.2 hw
          have h₂ : k = 0 := (e.1.2.2.2 hw).2
          have he := ((Bool.or_eq_true _ _).mp u).resolve_left
            (fun h₃ => ((Bool.or_eq_true _ _).mp h₃).elim
              (fun t => h₁.1 (Nat.beq_eq.mp t)) (fun t => h₁.2 (Nat.beq_eq.mp t)))
          by simpa only [a,h₂,hw] using he
        else
          have he := (allBelow_iff _ _).mp t k (Nat.lt_succ_of_le (e.1.1.trans a.le))
          by simpa only [a,Bool.eq_false_iff.mpr hw] using he
  | ⟨false,c,k,w⟩, e =>
    have a : w = false := Bool.eq_false_iff.mpr fun he => Bool.false_ne_true (e.1.2.2.2 he).1
    have b : edge q i j = false := e.2.1.symm
    have d : c = common q i j := e.2.2.1
    by
      simp only [testPair,b,Bool.false_eq_true,if_false] at h
      simpa only [a,d] using
        (allBelow_iff _ _).mp h k (Nat.lt_succ_of_le (e.1.1.trans d.le))

end T22.Price.Replay
