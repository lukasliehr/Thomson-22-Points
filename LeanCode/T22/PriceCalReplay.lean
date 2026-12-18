import T22.PriceCalEval
import T22.PriceSpeed

/-! C15. A nine-parameter check for each pair. The table row carries the
ordered degree pair, common-neighbor count and insertion class. -/
noncomputable section
namespace T22.Price.Cal.Batch
open Rank Rank.Labels CAP CAP.Enum Replay

def validKind (v : Scalar.Kind) :=
  Nat.ble v.i v.j && Nat.ble v.j 6 &&
   ((Nat.beq v.e 0 && Nat.ble v.c (Nat.add v.i 4)) ||
    (Nat.beq v.e 1 && Nat.beq v.c 2))

theorem validKind_sound {v : Scalar.Kind} (h : validKind v = true) : v.valid :=
  by simpa only [validKind,Scalar.Kind.valid,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,
    Nat.beq_eq,Nat.add_eq,and_assoc] using h

def stage (p : Payload) (M : Weights) (i j : Label) (k : ℕ) (z : TypeKey) : Bool :=
  frcN z.index fun d =>
    present k d &&
    accepts (fun t => slot 40 (M t) (i.val+23*j.val)) (basis d) (extra k d)
      (Quick.credit z) (Quick.debit p i j z)

def core (q : ℕ) (i j : Label) (f : TypeKey → Bool) :=
  if edge q i j then
    allBelow (fun h => f ⟨true,2,h,false⟩) 3 &&
    (Nat.beq (degree q i) 4 || Nat.beq (degree q j) 4 || f ⟨true,2,0,true⟩)
  else
    let c := common q i j
    allBelow (fun h => f ⟨false,c,h,false⟩) (c+1)

theorem core_sound {q : ℕ} {f : TypeKey → Bool} {i j : Label}
    (h : core q i j f = true) :
    ∀ z : TypeKey, z.allowed q i j → f z = true
  | ⟨true,c,k,w⟩, e =>
    have a : c = 2 := e.1.2.2.1 rfl
    have b : edge q i j = true := e.2.1.symm
    by
      rw [core, if_pos b] at h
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
      simp only [core,b,Bool.false_eq_true,if_false] at h
      simpa only [a,d] using
        (allBelow_iff _ _).mp h k (Nat.lt_succ_of_le (e.1.1.trans d.le))


def testPair (q : ℕ) (p : Payload) (M : Weights) (i j : Label) :=
  validKind (kind q i j) && frcN (kind q i j).key fun k => core q i j (stage p M i j k)

theorem stage_ok {p : Payload} {M : Weights} {i j : Label} {z : TypeKey}
    {v : Scalar.Kind}
    (h : stage p M i j v.key z = true) :
    rowOK v z (get M i j) ((record p).cost i j z) = true :=
  have a := (Packed.Fast.force z.index (fun d =>
    present v.key d &&
    accepts (fun t => slot 40 (M t) (i.val+23*j.val)) (basis d) (extra v.key d)
      (Quick.credit z) (Quick.debit p i j z))).symm.trans h
  let ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp a
  Bool.and_eq_true_iff.mpr ⟨hp,accepts_ok (z := fun t => slot 40 (M t) (i.val+23*j.val))
    (Quick.net_eq p i j z) ht⟩

theorem pair_sound {q : ℕ} {p : Payload} {i j : Label} (h : testPair q p (matrix p) i j = true)
    (z : TypeKey) (hz : z.allowed q i j) :
    (kind q i j).valid ∧ rowOK (kind q i j) z (fun k => gram (record p).F k i j)
      ((record p).cost i j z) = true :=
  let ⟨hv,hp⟩ := Bool.and_eq_true_iff.mp h
  have e := (Packed.Fast.force (kind q i j).key (fun k =>
    core q i j (stage p (matrix p) i j k))).symm.trans hp
  have a := stage_ok (v := kind q i j) (core_sound e z hz)
  ⟨validKind_sound hv, by simpa only [get_eq] using a⟩

end T22.Price.Cal.Batch
