import T22.SiteEstimate

/-! Integer table with four choices at each vertex for the star bound.
One graph6 neighborhood gather serves every edge at a vertex. -/
noncomputable section
namespace T22.Site
open CAP Rank Rank.Scalar Rank.Direct.Fast Rank.Direct.Wide Finset
open scoped RealInnerProductSpace

def cost (q x i j : ℕ) :=
  frcN (classify q i j) fun k =>
    if Nat.ble (count (neigh q i)) (count (neigh q j)) then cell k (pick x i) (pick x j)
    else cell k (pick x j) (pick x i)

def total (q x : ℕ) := addUp (fun j => addUp (fun i => cost q x i j) j) 22

def passed (q x : ℕ) := Nat.blt q (Nat.shiftLeft 1 234) &&
  Nat.blt (Nat.add 14304781 (Nat.shiftLeft 231 29)) (total q x)

theorem cost_eq {q : ℕ} (hq : q < 2^234) (x : ℕ) (i j : Label) (hij : i < j) :
    (cost q x i j : ℤ) - 2^29 = rawScore q x i j :=
  have f (x : ℕ) (t : ℕ → ℕ) : frcN x t = t x := rfl
  by simp only [cost, f, classify_eq hq i j hij, neigh_eq hq i, neigh_eq hq j, deg_eq,
    Nat.ble_eq, rawScore, score,kind_key,apply_ite (fun v : ℕ => (v:ℤ)), ite_sub]

private theorem triangle (f : ℕ → ℕ → ℕ) (j : Label) :
    (∑ k : Fin j.val, f k j.val) = ∑ i : Label, if i < j then f i.val j.val else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun i _ => Fin.castLE j.isLt.le i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun i _ k _ h => Fin.ext (congrArg (fun a : Fin 22 => a.val) h))
    (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

theorem total_eq (q x : ℕ) : total q x = pairs (fun i j => cost q x i j) := by
  simp only [total,addUp_eq,pairs]
  exact (sum_congr rfl (fun j _ => triangle (cost q x) j)).trans sum_comm

theorem const_pairs : pairs (fun _ _ => (2:ℝ)^29) = 231*2^29 :=
  have h := split_sum (fun _ _ => (2:ℝ)^29) (fun _ _ => rfl)
  by norm_num [Label] at h ⊢; linarith only [h]

theorem scaled_cost {q : ℕ} (hq : q < 2^234) (x : ℕ) :
    pairs (fun i j => (rawScore q x i j : ℝ)) = (total q x : ℝ) - 231 * 2^29 :=
  have he (i j : Label) (ij : i < j) : (rawScore q x i j : ℝ) = (cost q x i j : ℝ) - 2^29 :=
    by rw [← cost_eq hq x i j ij]; norm_num
  (pairs_congr he).trans ((pairs_sub _ _).trans (by
    rw [const_pairs]
    simp only [total_eq,pairs,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]))

/-- The coefficient bank is shared. A graph need only supply a single
44-bit integer encoding its 22 choices. Higher bits are irrelevant. -/
theorem exclusion {q x : ℕ} {Y : Config} (h : Bounds) (hy : admissible Y)
    (hm : Mesh Y q) (hs : Spectral Y q 185.28753615) (hp : passed q x = true) :
    185.28753615 < energy Y :=
  have hq : q < 2^234 := (Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hp).1).trans_eq
    (Nat.one_shiftLeft _)
  have ht : 14304781 + 231*2^29 < total q x := Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp hp).2
  have hr : (14304781:ℝ) + 231*2^29 < (total q x:ℝ) := by exact_mod_cast ht
  have hh := pairs_mono (entry_le h hy hm x)
  have he : pairs (target q x Y) = 250*(pairs (origin q Y) - pairs (fee (label q x) q Y)) :=
    (pairs_scale _ _).trans (congrArg ((250:ℝ) * ·) (pairs_sub _ _))
  have hb := base_bound (U := 185.28753615) (by norm_num)
  have hf := fee_bound (q := q) hy (label_lt hm.toValidCounts x)
  by
    rw [scaled_cost hq,pairs_scale,he] at hh
    linarith only [show base 185.28753615 + pairs (origin q Y) + rooted q Y ≤ energy Y - 185.28753615 from hs, hr, hh, hb, hf]

end T22.Site
