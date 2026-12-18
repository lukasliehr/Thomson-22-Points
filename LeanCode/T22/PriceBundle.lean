import T22.PriceMask

/-! Every candidate star of a vertex of degree d has a lane. Each
forbidden indicator gives a large positive credit in its lane only.
For a legal choice all these credits are zero. -/
noncomputable section
namespace T22.Price.Stripe
open CAP Finset
open T22.Packed.Fast (addUp addUp_eq)

structure Test where
  d : ℕ
  min : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ → ℕ
  ban : ℕ → Bool
  same : ℕ → ℕ → Bool

structure Small (r : Test) : Prop where
  degree : r.d ≤ 10
  min : r.min < 2^40
  A : r.A < 2^28
  B : r.B < 2^28
  C : r.C < 2^28
  p (i) : r.p i < 2^28
  q (i j) : r.q i j < 2^28

variable (r : Test)

def premium (i : ℕ) := r.p i + r.C + (if r.ban i then PEN else 0)
def repeatCost (i j : ℕ) := if r.same i j then PEN else 0

def pos (t : ℕ) :=
  BIAS + 2^39 + r.A * special r.d t + PEN * notAllowed r.d t +
  (∑ i ∈ range r.d, premium r i * bit t i) +
  ∑ i ∈ range r.d, ∑ j ∈ range i,
    (r.q i j * either t i j + repeatCost r i j * mixed t i j)

def neg (t : ℕ) :=
  r.min + (2^27 + r.B) * (∑ i ∈ range r.d, bit t i) +
     2^27 * ∑ i ∈ range r.d, ∑ j ∈ range i, either t i j

def scalar (x : ℕ) := Nat.mul x (ones 52 (Nat.shiftLeft 1 r.d))

def batchPos :=
  let x := Nat.add (Nat.add (scalar r (Nat.add BIAS 549755813888))
    (Nat.mul r.A (ext r.d))) (Nat.shiftLeft (bad r.d) 41)
  let y := addUp r.d fun i => Nat.mul (premium r i) (flags r.d i)
  let z := addUp r.d fun i => addUp i fun j => Nat.add
    (Nat.mul (r.q i j) (eitherWord r.d i j))
    (Nat.mul (repeatCost r i j) (bothWord r.d i j))
  Nat.add (Nat.add x y) z

def finishNeg (m : ℕ) (b n k : ℕ) :=
  Nat.add (Nat.add m (Nat.mul (Nat.add 134217728 b) n)) (Nat.mul 134217728 k)

theorem finishNeg_eq (m b n k : ℕ) :
    finishNeg m b n k = m+(2^27+b)*n+2^27*k :=
  by simp only [finishNeg,Nat.add_eq,Nat.mul_eq,show (2:ℕ)^27 = 134217728 by decide +kernel]

def batchNeg :=
  finishNeg (scalar r r.min) r.B (addUp r.d (flags r.d))
    (addUp r.d fun i => addUp i fun j => eitherWord r.d i j)

def test :=
  let F := scalar r BIAS
  Nat.beq (Nat.land (Nat.sub (batchPos r) (batchNeg r)) F) F

theorem forward (h : Small r) :
    packSum 52 (2^r.d) (pos r) = batchPos r :=
  have e : ∀ i ∈ range r.d, packSum 52 (2^r.d) (fun t => bit t i) = flags r.d i :=
    fun _ hi => flag_eq h.degree (mem_range.mp hi)
  have ee : ∀ i ∈ range r.d, ∀ j ∈ range i,
      packSum 52 (2^r.d) (fun t => either t i j) = eitherWord r.d i j :=
    fun _ hi _ hj => either_eq h.degree (mem_range.mp hi) (lt_trans (mem_range.mp hj) (mem_range.mp hi))
  have eb : ∀ i ∈ range r.d, ∀ j ∈ range i,
      packSum 52 (2^r.d) (fun t => mixed t i j) = bothWord r.d i j :=
    fun _ hi _ hj => mixed_eq h.degree (mem_range.mp hi) (lt_trans (mem_range.mp hj) (mem_range.mp hi))
  by
    have hs (a b : ℕ) : Nat.shiftLeft a b = a * 2^b := Nat.shiftLeft_eq _ _
    have hu := sum_congr (s₁ := range r.d) rfl fun i hi =>
      congrArg (premium r i * ·) (e i hi)
    have hv := sum_congr (s₁ := range r.d) rfl fun i hi =>
      sum_congr (s₁ := range i) rfl fun j hj =>
        congrArg₂ Nat.add (congrArg (r.q i j * ·) (ee i hi j hj))
          (congrArg (repeatCost r i j * ·) (eb i hi j hj))
    simp only [Nat.add_eq] at hv
    unfold pos
    simp only [packSum_add,packSum_mul, packSum_sum, ext_eq h.degree,bad_eq h.degree,batchPos,
      scalar,hs,Nat.mul_eq,Nat.add_eq,one_mul,addUp_eq,hu,hv,packSum_const 52 _ BIAS,packSum_const 52 _ (2^39),← ones_eq 52 _ (by decide),← add_mul,mul_comm PEN (bad r.d)]
    rfl


theorem backward (h : Small r) :
    packSum 52 (2^r.d) (neg r) = batchNeg r :=
  have hs (a b : ℕ) : Nat.shiftLeft a b = a * 2^b := Nat.shiftLeft_eq _ _
  have hu := sum_congr (s₁ := range r.d) rfl fun _ hi =>
    flag_eq h.degree (mem_range.mp hi)
  have hv := sum_congr (s₁ := range r.d) rfl fun i hi =>
    sum_congr (s₁ := range i) rfl fun _ hj =>
      either_eq h.degree (mem_range.mp hi) (lt_trans (mem_range.mp hj) (mem_range.mp hi))
  by
    unfold neg
    simp only [packSum_add,packSum_mul,packSum_sum,hu,hv]
    rw [packSum_const 52 (2^r.d) r.min,← ones_eq 52 (2^r.d) (by decide)]
    have hy : scalar r r.min = r.min * ones 52 (2^r.d) := by
      simp only [scalar,hs,one_mul]; rfl
    simp only [batchNeg,finishNeg_eq,hy,addUp_eq]

theorem single (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem sum_ten {d : ℕ} {f : ℕ → ℕ} {u : ℕ} (hd : d ≤ 10) (hf : ∀ i, i < d → f i ≤ u) :
    (∑ i ∈ range d, f i) ≤ 10*u :=
  calc
    _ ≤ ∑ _i ∈ range d, u := sum_le_sum fun _ hi => hf _ (mem_range.mp hi)
    _ = d*u := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hd

theorem neg_lt (h : Small r) (t : ℕ) : neg r t < 2^41 :=
  have h0 : (∑ i ∈ range r.d, bit t i) ≤ 10*1 :=
    sum_ten h.degree (fun _ _ => single _)
  have h1 : (∑ i ∈ range r.d, ∑ j ∈ range i, either t i j) ≤ 10*(10*1) :=
    sum_ten h.degree (fun _ hi => sum_ten (hi.le.trans h.degree) (fun _ _ => single _))
  have h2 := Nat.mul_le_mul (Nat.add_le_add_left h.B.le (2^27)) h0
  have h3 := Nat.mul_le_mul_left (2^27) h1
  have h4 := h.min
  by unfold neg; omega


theorem pos_lt (h : Small r) (t : ℕ) : pos r t < 2^52 :=
  have a : r.A * special r.d t ≤ 2^28*1 := Nat.mul_le_mul h.A.le (single _)
  have b := Nat.mul_le_mul_left PEN (show notAllowed r.d t ≤ 1 from single _)
  have c : (∑ i ∈ range r.d, premium r i * bit t i) ≤ 10*((2^28+2^28+PEN)*1) :=
    sum_ten h.degree fun i _ => Nat.mul_le_mul
      (Nat.add_le_add (Nat.add_le_add (h.p i).le h.C.le)
        (show (if r.ban i then PEN else 0) ≤ PEN by split <;> omega)) (single _)
  have f : (∑ i ∈ range r.d, ∑ j ∈ range i,
      (r.q i j * either t i j + repeatCost r i j * mixed t i j)) ≤
      10*(10*(2^28*1+PEN*1)) :=
    sum_ten h.degree fun i hi => sum_ten (hi.le.trans h.degree) fun j _ =>
      Nat.add_le_add (Nat.mul_le_mul (h.q i j).le (single _))
        (Nat.mul_le_mul (show repeatCost r i j ≤ PEN by unfold repeatCost; split <;> omega) (single _))
  by unfold pos; unfold PEN BIAS at *; omega

theorem pos_ge (t : ℕ) : BIAS ≤ pos r t :=
  by unfold pos; omega

theorem passed (h : Small r) (e : test r = true) (t : ℕ) (ht : t < 2^r.d) :
    BIAS + neg r t ≤ pos r t :=
  have bound (k : ℕ) : neg r k ≤ pos r k :=
    (neg_lt r h k).le.trans ((by decide : 2^41 ≤ BIAS).trans (pos_ge r k))
  have hs : scalar r BIAS = BIAS * ones 52 (2^r.d) :=
    congrArg (fun x => BIAS * ones 52 x) (Nat.one_shiftLeft _)
  have he := slots_bounds_of_and_hi 52 51 (2^r.d) BIAS (fun t => pos r t - neg r t)
    (by decide) (by decide) (fun k _ => (Nat.sub_le _ _).trans_lt (pos_lt r h k))
    (by rw [← packSum_sub 52 (2^r.d) (pos r) (neg r) (fun k _ => bound k),forward r h,
      backward r h,← ones_eq 52 _ (by decide : 0 < 52),show (2:ℕ)^52 - 2^51 = BIAS by decide +kernel,← hs]; exact Nat.beq_eq.mp e) t ht
  by have := bound t; omega

end T22.Price.Stripe
