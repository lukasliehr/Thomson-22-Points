import T22.RankSecondBank
import T22.FaceStrong
import T22.PricePaths
import T22.DirectCover

/-! Match the actual marked edges to the second rank bank. The full
nonedge domain uses all common paths and the lower crossing threshold. -/
noncomputable section
namespace T22.Rank.Direct.Second
open Labels Scalar Census Curve Finset
open scoped RealInnerProductSpace

variable {Y : Config} {q : ℕ} {i j : Label}

def fits (m : Mode) (q : ℕ) (Y : Config) (i j : Label) :=
  allowed m (kind q i j) ∧ inside (domain m (kind q i j)) ⟪Y i,Y j⟫

theorem joint (hy : State Y q) (h : i < j) : fits .joint q Y i j :=
  ⟨trivial,kind_contains hy.minimal.1 hy.toMesh h⟩

private theorem strong_range {x : ℝ} (hl : 0.475 ≤ x) (hu : x ≤ 0.795) :
    inside strongDomain x := by
  norm_num [inside, strongDomain]
  constructor <;> linarith

theorem strong (hy : State Y q) (h : i < j) (he : edge q i j = true)
    (hm : j ∉ Price.actual Y q i) : fits .strong q Y i j :=
  ⟨by simp [allowed,kind,he],
   strong_range (le_of_not_gt (fun ht => hm (Price.inserted.mpr ⟨he,ht⟩))) (hy.cap i j h.ne)⟩

theorem weak (hy : State Y q) (hm : j ∈ Price.actual Y q i) : fits .weak q Y i j :=
  let ⟨he,ht⟩ := Price.inserted.mp hm
  have hi := hy.deg i
  have hj := hy.deg j
  have ni := Price.noFour hy (Price.reverse.mp hm)
  have nj := Price.noFour hy hm
  ⟨by simp [allowed,kind,he]; omega, by
    norm_num [domain, inside, weakDomain]
    constructor <;> linarith only [hy.edgeLo i j he,ht]⟩

theorem full_lower (hy : State Y q) (hf : Full Y q) (i j : Label) :
    2*475000^2*(common q i j:ℝ) ≤
      (⟪Y i,Y j⟫ + 1)*(10^9*(205+795*(common q i j:ℝ))) :=
  let W := neighbors q i ∩ neighbors q j
  have hh : 2 * ((W.card:ℝ) * 0.475) ≤ ⟪Y i + Y j, ∑ k ∈ W, Y k⟫ :=
    calc
      _ = ∑ _k ∈ W, 2*(0.475:ℝ) := by simp only [sum_const,nsmul_eq_mul,mul_left_comm]
      _ ≤ _ := by
        rw [inner_sum]
        exact sum_le_sum fun k hk =>
          let ⟨a,b⟩ := mem_inter.mp hk
          (two_mul _).trans_le ((add_le_add (hf i k ((Price.neighbor _ _ _).mp a))
            (hf j k ((Price.neighbor _ _ _).mp b))).trans_eq (inner_add_left _ _ _).symm)
  have hd := Price.path_estimate hy W _ (by positivity) hh
  have hc : W.card = common q i j := common_card _ _ _
  by
    rw [Price.pathMin, hc] at hd
    rcases Nat.eq_zero_or_pos (common q i j) with h0 | h0
    · rw [h0]
      have h := gram_lower hy.minimal.1 i j
      norm_num
      linarith
    · have hn : 0 < (common q i j:ℝ) := Nat.cast_pos.mpr h0
      have hu := (div_le_iff₀ (by positivity)).mp (sub_le_iff_le_add.mp hd)
      exact le_of_mul_le_mul_left (by linarith only [hu]) hn

theorem full_nonedge (hy : State Y q) (hf : Full Y q) (nc : Drawing.NoCross Y 0.470)
    (h : i < j) (he : edge q i j = false) :
    inside (fullDomain (kind q i j)) ⟪Y i,Y j⟫ :=
  let u : ℤ := if common q i j = 0 then 115 else if common q i j = 1 then 435 else 470
  have hu : ⟪Y i,Y j⟫ ≤ (u:ℝ)/1000 :=
    if h0 : common q i j = 0 then
      by simpa [u,h0,show (0.115:ℝ)=115/1000 by norm_num] using! hy.gapZero i j h he h0
    else if h1 : common q i j = 1 then
      by simpa [u,h1,show (0.435:ℝ)=435/1000 by norm_num] using! hy.gapOne i j h he h1
    else
      by simpa [u,h0,h1,show (0.470:ℝ)=470/1000 by norm_num] using!
        (hy.nonedge_strict hf nc h.ne he).le
  have hd : 0 < 10^9 * (205 + 795*(common q i j:ℝ)) := by positivity
  have hb := mul_le_mul_of_nonneg_right hu hd.le
  have hl := full_lower hy hf i j
  by
    simp only [inside, fullDomain, show (kind q i j).e = 0 by simp [kind,he],
      show (kind q i j).c = common q i j from rfl, if_true, Kind.rise, Int.cast_sub,
      Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
    dsimp only [u] at hb
    constructor <;> linarith only [hl,hb]

theorem full (hy : State Y q) (hf : Full Y q) (nc : Drawing.NoCross Y 0.470)
    (h : i < j) : fits .full q Y i j :=
  ⟨trivial,
   match he : edge q i j with
   | false => full_nonedge hy hf nc h he
   | true => by
      simpa only [domain,fullDomain, if_neg (show (kind q i j).e ≠ 0 by simp [kind,he])] using!
         strong_range (hf i j he) (hy.cap i j h.ne)⟩

end T22.Rank.Direct.Second
