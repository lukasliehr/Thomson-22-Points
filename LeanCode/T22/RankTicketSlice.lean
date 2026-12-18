import T22.RankTicketWords

/-! A compressed ordered handoff. Each step first matches a consecutive
run of survivors pointwise. It then checks one exclusion certificate.
The eight single-star certificates use the indices of their original rows. -/
noncomputable section
namespace T22.Rank.Direct.Second
open CAP CAP.Enum Census

def special (i : ℕ) :=
  i = 6622 ∨ i = 9097 ∨ i = 33117 ∨ i = 59817 ∨ i = 64323 ∨ i = 98532 ∨
    i = 105567 ∨ i = 110252

def oneOfEight (i : ℕ) : Bool :=
  i == 6622 || i == 9097 || i == 33117 || i == 59817 || i == 64323 ||
    i == 98532 || i == 105567 || i == 110252

def Selected (g : ℕ) := ∃ i, special i ∧ residual.row i = g

def accept (m : Mode) (g w : ℕ) : Bool :=
  if Nat.blt w 17592186044416 then Site.passed g w
  else if Nat.blt w 35184372088832 then
    let i := Nat.sub w 17592186044416
    oneOfEight i && Nat.beq (residual.row i) g
  else pass m g w

def Rejected (m : Mode) (g : ℕ) : Prop :=
  (∃ r, pass m g r = true) ∨ (∃ x, Site.passed g x = true) ∨ Selected g

theorem reason {m : Mode} {g w : ℕ} (h : accept m g w = true) : Rejected m g :=
  if h₁ : Nat.blt w 17592186044416 = true then
    .inr (.inl ⟨w, by simpa only [accept, if_pos h₁] using h⟩)
  else if h₂ : Nat.blt w 35184372088832 = true then
    have ht : special (w-17592186044416) ∧ residual.row (w-17592186044416) = g := by
      simpa only [accept, if_neg h₁, if_pos h₂, oneOfEight, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, Nat.beq_eq, Nat.sub_eq, special, or_assoc] using h
    .inr (.inr ⟨_,ht⟩)
  else .inl ⟨w,by simpa only [accept,if_neg h₁,if_neg h₂] using h⟩

def Block (m : Mode) (p q : Stream) (i n : ℕ) :=
  ∀ k, i ≤ k → k < i+n → q.has (p.row k) ∨ Rejected m (p.row k)

variable {m : Mode} {p q : Stream} {i a b : ℕ}

theorem join (h : Block m p q i a) (t : Block m p q (i+a) b) : Block m p q i (a+b) :=
  fun k hl hu => if hb : k < i+a then h k hl hb else t k (by omega) (by omega)

def matchRun (p q : Stream) (i j n : ℕ) :=
  Nat.ble (Nat.add j n) q.size &&
    allBelow (fun k => Nat.beq (p.row (Nat.add i k)) (q.row (Nat.add j k))) n

theorem matched {j : ℕ} (h : matchRun p q i j a = true) : Block m p q i a :=
  fun k hl hu =>
    let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have hj : j+a ≤ q.size := Nat.le_of_ble_eq_true h1
    have eq : p.row (i+(k-i)) = q.row (j+(k-i)) :=
      Nat.beq_eq.mp ((allBelow_iff _ _).mp h2 (k-i) (by omega))
    .inl ⟨j+(k-i),by omega,by rw [← eq, Nat.add_sub_of_le hl]⟩

def skip (w : ℕ) := Nat.land w 65535
def scan (m : Mode) (p q : Stream) : ℕ → ℕ → List ℕ → ℕ → Bool
  | i,j,[],n => matchRun p q i j n
  | i,j,w::l,n =>
    let a := skip w
    matchRun p q i j a &&
      ((frcN (p.row (i+a)) fun g => accept m g (Nat.shiftRight w 16)) &&
        scan m p q (i+a+1) (j+a) l n)

def len : List ℕ → ℕ → ℕ
  | [], n => n
  | w::l, n => skip w + (1 + len l n)

theorem checked (m : Mode) (p q : Stream) :
    ∀ i j ws n, scan m p q i j ws n = true → Block m p q i (len ws n)
  | _,_,[],_,h => matched h
  | i,j,w::l,n,h =>
    let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    let ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp h2
    have r : Rejected m (p.row (i+skip w)) := reason (w := Nat.shiftRight w 16) h3
    have a : Block m p q (i+skip w) 1 :=
      fun k hl hu => .inr ((show k = i+skip w by omega).symm ▸ r)
    join (matched h1) (join a (checked m p q _ _ l n h4))

end T22.Rank.Direct.Second
