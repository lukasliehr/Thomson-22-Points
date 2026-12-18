import T22.LocalStrongSieve
import T22.LocalStrongCarry
import T22.RankTriples

/-! The integral comparison for each ordinary leaf. -/
namespace T22.Strong.Ordinary
open CAP Finset Rank Rank.Labels Packed Packed.Fast
open scoped RealInnerProductSpace
noncomputable section

abbrev point (tags n w : ℕ) (l u : Range) (i j : Label) : ℕ :=
  sieve.pair n 32 (tagAt tags i j) i j (l i j) (u i j) (slot 9 w (index i j))

def raw (tags n w : ℕ) (l u : Range) : ℕ :=
  let g := sieve.G n
  tot (fun i => tot (ticket tags w l u (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) i) 22) 22

private theorem unpack (g : Fin 7 → ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (frcN (g 0) fun a => frcN (g 1) fun b => frcN (g 2) fun c =>
      frcN (g 3) fun d => frcN (g 4) fun e => frcN (g 5) fun f' =>
        frcN (g 6) fun g' => f a b c d e f' g') = f (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) := by
  simp only [Fast.force]

theorem unpack_leaf (tags n w : ℕ) (l u : Range) :
    checkLeaf tags n w l u = totalOK (raw tags n w l u) (sieve.diagonals n) :=
  unpack (sieve.G n) (checkGrams tags w l u)

theorem ticket_eq (tags n w : ℕ) (l u : Range) (i j : Label) :
    ticket tags w l u (sieve.G n 0) (sieve.G n 1) (sieve.G n 2) (sieve.G n 3)
      (sieve.G n 4) (sieve.G n 5) (sieve.G n 6) i j =
      if i < j then point tags n w l u i j else 0 :=
  have he (k : Label) : vertex k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  by simp only [ticket,Nat.blt_eq,← Fin.lt_def,he]; rfl

theorem raw_cast (tags n w : ℕ) (l u : Range) :
    (raw tags n w l u : ℝ) = pairs (fun i j => (point tags n w l u i j : ℝ)) := by
  simp only [raw,tot_eq,pairs,ticket_eq,apply_ite Nat.cast,Nat.cast_zero]

theorem total_sound {m t : ℕ} (h : totalOK m t = true) :
    m < bad ∧
      (2:ℝ)^56 * 185.28753615 + 2^26 * (t - 7*22*34359738368) <
        (m:ℝ) - 231 * (2^62 + 2^34) :=
  let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have he : 18528753615 * 72057594037927936 +
      100000000 * (231 * 4611686035607257088 + 67108864 * t) <
      100000000 * (m + 67108864 * (7*22*34359738368)) := Nat.blt_eq.mp h₂
  have hr := (Nat.cast_lt (α := ℝ)).mpr he
  ⟨Nat.blt_eq.mp h₁,by push_cast at hr; linarith only [hr]⟩

theorem point_le (f : Label → Label → ℕ) {i j : Label} (hij : i < j) :
    (f i j:ℝ) ≤ pairs (fun a b => (f a b:ℝ)) :=
  let g := fun a b => if a < b then (f a b:ℝ) else 0
  have hn (a b) : 0 ≤ g a b := by unfold g; split <;> positivity
  calc
    _ = g i j := (if_pos hij).symm
    _ ≤ ∑ k, g i k := single_le_sum (fun k _ => hn i k) (mem_univ j)
    _ ≤ _ := single_le_sum (f := fun a => ∑ k, g a k)
      (fun a _ => sum_nonneg fun k _ => hn a k) (mem_univ i)

variable {Y : Config} {q tags n w : ℕ} {l u : Range}

def Contains (q : ℕ) (Y : Config) (l u : Range) : Prop :=
  ∀ i j, i < j → Bern.grid 32 (Bern.tag q i j) (l i j) ≤ ‖Y i-Y j‖ ∧
    ‖Y i-Y j‖ ≤ Bern.grid 32 (Bern.tag q i j) (u i j)

theorem leaf_sound (hs : Census.State Y q) (hp : Price.Compatible Y q) (hf : Census.Full Y q)
    (ha : tagOk q tags = true) (hr : Contains q Y l u)
    (h : checkLeaf tags n w l u = true) : 185.28753615 < energy Y :=
  let F := sieve.factors n
  let f := point tags n w l u
  have hv := total_sound ((unpack_leaf _ _ _ _ _).symm.trans h)
  have h₁ (i j : Label) (hij : i < j) :
      (f i j:ℝ) - (2^62+2^34) ≤
      2^56*‖Y i-Y j‖⁻¹ - 2^27*Rank.charge F Y i j :=
    have he := tag_at ha hij
    have hsmall : f i j < bad :=
      (Nat.cast_lt (α := ℝ)).mp ((point_le f hij).trans_lt
        ((raw_cast tags n w l u).symm.trans_lt (Nat.cast_lt.mpr hv.1)))
    have hl := hr i j hij
    sieve.pair_bound n hs.minimal.1 i j (Or.inl rfl)
      (he.trans_lt (Bern.tag_lt hp hf i j)) (he.symm ▸ hl.1) (he.symm ▸ hl.2) hsmall
  have h₂ : (raw tags n w l u:ℝ) - 231*(2^62+2^34) ≤
      2^56*energy Y - 2^27*pairs (Rank.charge F Y) := by
    simpa only [raw_cast,pairs_sub,pairs_scale,TripleSum.pairs_constant] using! pairs_mono h₁
  have h₃ : (sieve.diagonals n:ℝ) = 7*22*34359738368 + (traceZ F:ℝ) := by
    exact_mod_cast sieve.diag_total n
  by linarith only [h₂,h₃,hv.2,zonal_trace F hs.minimal.1 (by decide)]

end
end T22.Strong.Ordinary
