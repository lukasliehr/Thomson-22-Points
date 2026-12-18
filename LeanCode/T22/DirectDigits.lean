import T22.DirectKernel

/-! Offset cancellation and bounds for the direct 36-bit scalar products. -/
noncomputable section
namespace T22.Rank.Direct
open CAP CAP.PSD Finset Fast

def Good (n x : ℕ) : Prop :=
  x < 2^(w*n) ∧ ∀ i < n, slot w x i ≤ 2*c

def comp (x i : ℕ) : ℤ := (slot w x i : ℤ) - c

def product (n x y : ℕ) : ℤ :=
  ∑ k ∈ range n, comp x k * comp y k

variable {x y n : ℕ}

theorem row_ok (h : valid x = true) {i : ℕ} (hi : i < 22) : Good 21 (u x i) :=
  have hm := (CAP.Enum.allBelow_iff _ _).mp h _ hi
  let ⟨hx,hg⟩ := colOk_sound w 21 14 _ (by decide) (by decide) hm
  ⟨hx,fun k hk => (hg k hk).le.trans_eq (by decide)⟩

theorem Good.lt (h : Good n x) (k : ℕ) (hk : k < n) :
    slot w x k < 2^15 := (h.2 _ hk).trans_lt (by decide)

theorem Good.enc (h : Good n x) (k : ℕ) (hk : k < n) :
    |comp x k| ≤ (c:ℤ) :=
  have he := h.2 k hk
  by rw [comp,abs_le]; constructor <;> omega

theorem product_bound (hx : Good n x) (hy : Good n y) (hn : n ≤ 22) :
    |product n x y| < (Bin.biasZ:ℤ) := by
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  have ht : (∑ _ ∈ range n, (c:ℤ)*c) < Bin.biasZ := by
    simp only [sum_const,card_range,nsmul_eq_mul]
    norm_num [c,Bin.biasZ]
    omega
  refine lt_of_le_of_lt ?_ ht
  exact sum_le_sum fun k hk => by
    rw [abs_mul]
    exact mul_le_mul (hx.enc _ (mem_range.mp hk)) (hy.enc _ (mem_range.mp hk))
      (abs_nonneg _) (Nat.cast_nonneg _)

theorem product_eq (hx : Good n x) (hy : Good n y) (hl : 0 < n) (hn : n ≤ 22) :
    product n x y =
      (dotP w n x (revP w y n):ℤ) + n*((c:ℤ)*c) -
        c*((dotP w n x (ones w n):ℤ) + dotP w n y (ones w n)) :=
  have he : n < 2^5 := by omega
  have hd := dotP_eq w n 15 5 x y hl he (by decide) hx.1 hx.lt hy.lt
  have ha := dotP_ones w n 15 5 x hl he (by decide) hx.1 hx.lt
  have hb := dotP_ones w n 15 5 y hl he (by decide) hy.1 hy.lt
  by rw [hd,ha,hb]; exact sum_offset n (slot w x) (slot w y) c

private theorem clip (a b c : ℕ) (d : ℤ)
    (he : d = (a:ℤ) - b) (hl : |d| < c) : ((a+c-b:ℕ):ℤ) - c = d := by
  rw [abs_lt] at hl
  omega

theorem code_eq (hx : Good n x) (hy : Good n y) (hl : 0 < n) (hn : n ≤ 22) :
    (code n x y : ℤ) - Bin.biasZ = product n x y := by
  simp only [code, Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
    show ∀ a b : ℕ, a + (Bin.biasZ+b) = a+b+Bin.biasZ by intros; omega]
  refine clip _ _ _ _ ?_ (product_bound hx hy hn)
  rw [product_eq hx hy hl hn]
  simp only [Nat.cast_add,Nat.cast_mul]

theorem code_lt (hx : Good n x) (hy : Good n y) (hl : 0 < n) (hn : n ≤ 22) :
    code n x y < 2^32 :=
  have he := code_eq hx hy hl hn
  have hu := (abs_lt.mp (product_bound hx hy hn)).2
  by unfold Bin.biasZ at *; omega

end T22.Rank.Direct

