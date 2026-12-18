import T22.PriceChartMinimum

/-! Linear operations on signed lane values need no carry bound until
a minimum or a sign test. At that point all slots receive a common
offset and the proven magnitude bound recovers the signed values. -/
noncomputable section
namespace T22.Price.Chart.Batch
open Finset CAP
open Tri (Vec Index Input)
set_option maxHeartbeats 1600000

def seq (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, f i * 2^(64*i)

def repeatZ (n : ℕ) (x : ℤ) := x * (ones 64 n:ℤ)

theorem seq_eq {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) : seq n f = seq n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem seq_add (n : ℕ) (f g : ℕ → ℤ) :
    seq n (fun i => f i + g i) = seq n f + seq n g :=
  by simp only [seq,add_mul,sum_add_distrib]

theorem seq_sub (n : ℕ) (f g : ℕ → ℤ) :
    seq n (fun i => f i - g i) = seq n f - seq n g :=
  by simp only [seq,sub_mul,sum_sub_distrib]

theorem seq_mul (n : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    seq n (fun i => c*f i) = c * seq n f :=
  by simp only [seq,mul_sum,mul_assoc]

theorem seq_sum {α : Type} (n : ℕ) (s : Finset α) (f : α → ℕ → ℤ) :
    seq n (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, seq n (f k) :=
  by simp only [seq,sum_mul]; exact sum_comm

theorem seq_nat (n : ℕ) (f : ℕ → ℕ) :
    seq n (fun i => (f i:ℤ)) = packSum 64 n f :=
  by simp only [seq,packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem seq_const (n : ℕ) (c : ℤ) : seq n (fun _ => c) = repeatZ n c := by
  rw [repeatZ,ones_eq _ _ (by decide),← seq_nat,← seq_mul]
  simp only [Nat.cast_one,mul_one]

theorem seq_cast {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) :
    seq n f = (packSum 64 n (fun i => (f i).toNat):ℤ) :=
  (seq_eq (g := fun i => ((f i).toNat:ℤ))
    (fun i hi => (Int.toNat_of_nonneg (h i hi)).symm)).trans (seq_nat _ _)

theorem seq_toNat {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) :
    (seq n f).toNat = packSum 64 n (fun i => (f i).toNat) :=
  by rw [seq_cast h,Int.toNat_natCast]

theorem seq_decode {n x : ℕ} (h : x < 2^(64*n)) :
    seq n (fun i => (slot 64 x i:ℤ)) = x :=
  (seq_nat _ _).trans (congrArg Nat.cast (packSum_slot _ _ _ h))

def tight (n : ℕ) (f : ℕ → ℤ) := ∀ i < n, |f i| < (2:ℤ)^62

def shifted (n : ℕ) (x : ℤ) := (x + repeatZ n (2^62)).toNat
def pick (n : ℕ) (x y : ℤ) :=
  (lesser n (shifted n x) (shifted n y):ℤ) - repeatZ n (2^62)

variable {n : ℕ} {f g : ℕ → ℤ}

theorem tight.low (h : tight n f) (i) (hi : i < n) : 0 ≤ f i + 2^62 :=
  by have := (abs_lt.mp (h i hi)).1; omega

theorem tight.small (h : tight n f) : Small n (fun i => (f i + 2^62).toNat) :=
  fun i hi => show (f i+2^62).toNat < 2^63 from by have := (abs_lt.mp (h i hi)).2; omega

theorem tight.min (h : tight n f) (e : tight n g) : tight n (fun i => min (f i) (g i)) :=
  fun i hi => show |Min.min (f i) (g i)| < (2:ℤ)^62 from by cases min_choice (f i) (g i) with
    | inl a => rw [a]; exact h _ hi
    | inr a => rw [a]; exact e _ hi

theorem tight.shift (h : tight n f) :
    shifted n (seq n f) = packSum 64 n (fun i => (f i+2^62).toNat) := by
  rw [shifted,← seq_const,← seq_add,seq_toNat h.low]

theorem pick_seq (h : tight n f) (e : tight n g) :
    pick n (seq n f) (seq n g) = seq n (fun i => min (f i) (g i)) := by
  rw [pick,h.shift,e.shift,minimum h.small e.small,sub_eq_iff_eq_add,←seq_const,←seq_add,
    seq_cast (h.min e).low]
  exact congrArg Nat.cast (packSum_congr _ _ fun i _ => by omega)

def six (n : ℕ) (u : Input → ℤ) :=
  pick n (pick n (pick n (u 0) (u 1)) (pick n (u 2) (u 3))) (pick n (u 4) (u 5))

def least (u : Input → ℤ) :=
  min (min (min (u 0) (u 1)) (min (u 2) (u 3))) (min (u 4) (u 5))

theorem least_le (u : Input → ℤ) (i : Input) : least u ≤ u i :=
  by fin_cases i <;> simp [least]

theorem least_tight {F : Input → ℕ → ℤ} (h : ∀ a, tight n (F a)) :
    tight n (fun i => least (fun a => F a i)) :=
  tight.min (tight.min (tight.min (h 0) (h 1)) (tight.min (h 2) (h 3))) (tight.min (h 4) (h 5))

theorem six_eq {F : Input → ℕ → ℤ} (h : ∀ a, tight n (F a)) :
    six n (fun a => seq n (F a)) = seq n (fun i => least (fun a => F a i)) := by
  rw [six,pick_seq (h 0) (h 1),pick_seq (h 2) (h 3),pick_seq (h 4) (h 5),
      pick_seq ((h 0).min (h 1)) ((h 2).min (h 3)),
      pick_seq (((h 0).min (h 1)).min ((h 2).min (h 3))) ((h 4).min (h 5))]
  rfl

end T22.Price.Chart.Batch
