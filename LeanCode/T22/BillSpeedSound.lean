import T22.BillBasis

/-! Convert the 7 independent signs to one correction for the entire
packed sum. This is exact for every certificate, including coefficients
on the bias boundary. -/
noncomputable section
namespace T22.Price.Simple
open CAP CAP.Enum Rank Rank.Labels Replay Finset
open Quick (mag column high bias credit debit)
open Lanes (Order Box)

theorem limit {b : Box} (h : Lanes.Good b) (i : Order) :
    b.p i ≤ 536870911 * ones 64 512 :=
  have hb : Lanes.fits (b.p i) = true :=
    Lanes.every_spec (Bool.and_eq_true_iff.mp h.sized).2 i
  let ⟨hc,hd⟩ := Lanes.fits_spec _ hb
  calc
    _ = packSum 64 512 (slot 64 (b.p i)) := hc.symm
    _ ≤ packSum 64 512 (fun _ => 536870911) :=
      sum_le_sum fun j hj => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hd j (mem_range.mp hj)))
    _ = _ := by rw [packSum_const,ones_eq _ _ (by decide)]

theorem correct_aux (x p b c : ℕ) (h : p ≤ c) :
    x*p + (b-x)*c =
      (x-b+(b-x))*(if x < b then c-p else p) + b*p :=
  if e : x < b then
    have he := Nat.sub_add_cancel e.le
    have hv := Nat.sub_add_cancel h
    by
      rw [if_pos e,Nat.sub_eq_zero_of_le e.le,zero_add]
      exact calc
        x*p + (b-x)*c = x*p + (b-x)*(c-p+p) := by rw [hv]
        _ = (b-x)*(c-p) + (b-x+x)*p := by ring
        _ = _ := by rw [he]
  else
    have q := Nat.le_of_not_gt e
    by rw [if_neg e,Nat.sub_eq_zero_of_le q,zero_mul,add_zero,add_zero,← add_mul,Nat.sub_add_cancel q]

theorem short (z : Quick.Weights) :
    seven (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) = Lanes.add z := by
  rw [Lanes.add_spec]
  simp only [seven,Nat.add_eq, Fin.sum_univ_succ,Finset.univ_eq_empty, Finset.sum_empty, add_zero,add_assoc]
  rfl

theorem price_eq (z : Quick.Weights) (b : Box) (h : Lanes.Good b) (k : ℕ) :
    price7 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) b k = Quick.cost z b k := by
  have c (i : Order) :
      z i * b.p i + neg (z i)*(536870911 * ones 64 512) =
      mag (z i) * column (z i) (b.p i) + 34359738368 * b.p i := by
    simp only [column,Nat.blt_eq,mag,bias,neg,Nat.sub_eq,Nat.add_eq,Nat.mul_eq]
    exact correct_aux _ _ _ _ (limit h i)
  have e := Finset.sum_congr (s₁ := (Finset.univ : Finset Order)) rfl fun i _ => c i
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at e
  unfold price7 biasSum Quick.cost
  rw [short (fun i => neg (z i)), short b.p,short (fun i => Nat.mul (z i) (b.p i))]
  have shift (x i : ℕ) : Nat.shiftLeft x i = x * 2^i := Nat.shiftLeft_eq x i
  simp only [Lanes.add_spec,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,shift]
  apply Nat.sub_eq_of_eq_add
  rw [show (2:ℕ)^35 = 34359738368 by decide, show (2:ℕ)^30 = 1073741824 by decide]
  calc
    _ = k*ones 64 512 + b.q*1073741824 +
        ((∑ i, z i*b.p i) + (∑ i, neg (z i)) * (536870911*ones 64 512)) := by ring
    _ = _ := by rw [e]; ring

theorem width_eq (z : Quick.Weights) :
    width (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) = Quick.size z := by
  rw [width, short (fun i => mag (z i))]
  rfl

theorem accept_eq (z : Quick.Weights) (b : Box) (h : Lanes.Good b) (P N : ℕ) :
    accept (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (Quick.size z) b P N =
      Quick.accepts z b P N := by
  have force {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  have shift (x i : ℕ) : Nat.shiftLeft x i = x * 2^i := Nat.shiftLeft_eq x i
  simp only [accept, Quick.accepts,force,shift,price_eq z b h]
  rfl


def compareWith (q : ℕ) (i j : Label) (op : TypeKey → Bool) :=
  if edge q i j then
    allBelow (fun h => op ⟨true,2,h,false⟩) 3 &&
      (Nat.beq (Direct.Fast.count (Quick.neighbors q i)) 4 ||
       Nat.beq (Direct.Fast.count (Quick.neighbors q j)) 4 || op ⟨true,2,0,true⟩)
  else
    let n := Direct.Fast.count (Nat.land (Quick.neighbors q i) (Quick.neighbors q j))
    allBelow (fun h => op ⟨false,n,h,false⟩) (n+1)

def funAt (p : Payload) (i j : Label) (z : Quick.Weights) (u : ℕ) (t : TypeKey) :=
  accept (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) u (Lanes.shared t.index) (credit t) (debit p i j t)

theorem fun_eq (p : Payload) (i j : Label) (M : Quick.Weights) :
    let z := fun k => slot40 (M k) i j
    funAt p i j z (Quick.size z) = Quick.row p M i j := by
  let z := fun k => slot40 (M k) i j
  funext t
  unfold Quick.row
  have he : (fun k => slot 40 (M k) (i.val+23*j.val)) = z := rfl
  rw [he]
  exact accept_eq z _ (Lanes.shared_good t.index) (credit t) (debit p i j t)

theorem compare_eq (q : ℕ) (i j : Label) (p : Payload) (z : Quick.Weights) :
    test q p i j (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) =
    compareWith q i j (funAt p i j z (Quick.size z)) := by
  have force {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  change frcN (width (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)) (fun u => compareWith q i j (funAt p i j z u)) = _
  rw [force,width_eq z]

theorem standard (q : ℕ) (i j : Label) (p : Payload) (M : Quick.Weights) :
    compareWith q i j (Quick.row p M i j) = Quick.pair q p M i j := rfl

theorem test_eq (q : ℕ) (p : Payload) (i j : Label) (M : Quick.Weights) :
    test q p i j (slot40 (M 0) i j) (slot40 (M 1) i j) (slot40 (M 2) i j)
      (slot40 (M 3) i j) (slot40 (M 4) i j) (slot40 (M 5) i j) (slot40 (M 6) i j) =
    Quick.pair q p M i j :=
  by
    rw [compare_eq q i j p (fun k => slot40 (M k) i j), ← standard q i j p M]
    exact congrArg (compareWith q i j) (fun_eq p i j M)

theorem sevenForce (a b c d e f g : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (frcN a fun A => frcN b fun B => frcN c fun C => frcN d fun D =>
      frcN e fun E => frcN f fun H => frcN g fun G => F A B C D E H G) = F a b c d e f g :=
  rfl

theorem fix_eq (q : ℕ) (p : Payload) (M : Quick.Weights) (i j : Label) :
    fix q p (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) i j =
    (!Nat.blt i.val j.val || Quick.pair q p M i j) := by
  unfold fix
  apply congrArg (fun x => !Nat.blt i.val j.val || x)
  exact (sevenForce _ _ _ _ _ _ _ (test q p i j)).trans (test_eq q p i j M)

theorem allOK_eq (q : ℕ) (p : Payload) : allOK q p = Quick.allOK q p :=
  let M := matrix p
  have h := sevenForce (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6)
    (fun a b c d e f g => allPairs (fix q p a b c d e f g))
  h.trans (congrArg allPairs (funext fun i => funext fun j => fix_eq q p M i j))
#print axioms allOK_eq
end T22.Price.Simple
