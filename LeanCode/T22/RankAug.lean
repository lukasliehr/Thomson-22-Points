import T22.RankSpectral

/-! The four appended factor rows are the trailing rows of the original
20×20 triangular factor. Its leading 16 rows are R followed by four zeros.
The five additional matrices are represented by four columns apiece.
Every factor in this file has denominator 2^49. -/
noncomputable section
namespace T22.Rank.Aug
open Finset Labels
open scoped RealInnerProductSpace

def raw (i r : ℕ) := Scalar.digit 0x80000000544dc52480000000125353627ffffffed7dcc64a7ffffffe452dbc7a800000014712d0c68000000a9ec6636e800000121e7ddd177ffffff541a4d02e800000097ccb9ded7fffffb7125fbec98000000d3ab4b67f8000001b9d0f8c127ffffdbff9add7827ffff9dc639375f47ffffa7d5b329b578000075db1493dc47ffffe726ff81240800004ef49e1fffe800005a10207a1047ffff33110157f188000000000000000800000029565c2f37fffffffcf12bea17fffffffac92b53d7ffffffc7de841498000000979f2a5f080000010ca95db077ffffff88de1a07980000000f44dc66c7fffffc1109de97980000001b2b9d37380000014a9a5c77b7ffffde7d53a5f777ffffa41666385177ffffa1bc09fb20f80000359793a35a97ffffe44f65dd2a6800004cabb9a0e4480000120ad73ae8a7ffffb4b22e0d54d800000000000000080000000000000008000000244556a6d7fffffffa84445747ffffffe4d198a648000000a5533e6838000001165df52e67ffffffb754fe8f77ffffff7b6cde0f37fffffcec6639cf37ffffffad431697380000015ad071f8b7ffffeaaa4ce5a867ffffc5ea505030f7ffffc0d5057ec378000018617cd26197ffffeba1aad7ba78000021b4b119b527ffffef47a9392ab80000360a1739260800000000000000080000000000000008000000000000000800000038db0834380000003c872be13800000092172dc738000000f9f8c6f0580000001379c52467fffffeb964bf1f17fffffdc4f1a18d77fffffebc777c4e8800000124f59636e7fffff5ad3585f317ffffe54bf0b0cd87fffff01a155f75a800003b4dd2f71e47ffffff9d3903f1d7ffffe9e3620857e7ffffc9cf66465df80000d729774c2c9 64 (20*i+r)
def extra (k i r : ℕ) := Scalar.digit 0x8000000363b4de60800000012d105cf180000002698ec10180000267bfed79fe80000000000000008000000427146bb480000001c5bc2678800002d906bae73c80000000000000008000000000000000800000030c233fe180000287567c97e48000000000000000800000000000000080000000000000008000029a1a09108c800000037a7a50397ffffffd992904578000000097e70ef98000237064b7e1478000000000000000800000048bbb35ff80000003d59d380a80002425be93605c80000000000000008000000000000000800000041e9017d280002504877b20b9800000000000000080000000000000008000000000000000800025fdc899a52880000004434546c78000000a994e9a2c800000036cd142058000422074ddd42a8000000000000000800000072b3a52d9800000042b870f7c800043a7dfcf0e16800000000000000080000000000000008000000609803729800046240bfc1b93800000000000000080000000000000008000000000000000800049d5a99d74a080000005e240cfb080000002f26f18968000000d4892bf6c80005ecb25d8f6bb8000000000000000800000034685dd2d800000087483dbc080006093226a06688000000000000000800000000000000080000007bfef815a800063aa261166738000000000000000800000000000000080000000000000008000685510da88b680000003c781bc8780000002538cd8ff80000000fd25984c80012e62c65123d2800000000000000080000002c603fffd800000012097f67c80012f4060a61b6680000000000000008000000000000000800000047325358f8001304025a93ac9800000000000000080000000000000008000000000000000800131c98964579f 64 (16*k+4*i+r)

def cls (q : ℕ) (i : Label) := min (degree q i) 7 - 4
def h (i r : ℕ) := (raw i r:ℝ)/2^49
def y (i k r : ℕ) := (extra k i r:ℝ)/2^49

def corr (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  ∑ r ∈ range 16, h (cls q i) r * Scalar.phi (edge q i j).toNat ⟪Y i,Y j⟫ r

def power (q : ℕ) (Y : Config) (r : ℕ) (i j : Label) : ℝ :=
  ∑ k ∈ range 5, y (cls q i) k r * y (cls q j) k r * leg (k+1) ⟪Y i,Y j⟫

def hNorm (q : ℕ) := ∑ i, ∑ r ∈ range 16, h (cls q i) r ^ 2
def tailNorm (q : ℕ) := ∑ i, ∑ r ∈ range 4, h (cls q i) (16+r) ^ 2
def yNorm (q : ℕ) (r : ℕ) := ∑ i, ∑ k ∈ range 5, y (cls q i) k r ^ 2

def diag (q : ℕ) (i : Label) : ℝ :=
  (∑ r ∈ range 16, h (cls q i) r ^ 2) +
  (∑ r ∈ range 4, h (cls q i) (16+r) ^ 2) +
  ∑ r ∈ range 4, ∑ k ∈ range 5, y (cls q i) k r ^ 2

def fee (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  2*(corr q Y i j + corr q Y j i) + (diag q i + diag q j)/21 +
  ∑ r ∈ range 4, 2 * power q Y r i j

def price (q : ℕ) (Y : Config) (i j : Label) : ℝ :=
  Scalar.origin q Y i j - fee q Y i j

variable {Y : Config}

theorem diag_sum (q : ℕ) :
    ∑ i, diag q i = hNorm q + tailNorm q + ∑ r ∈ range 4, yNorm q r := by
  simp only [diag, hNorm, tailNorm, yNorm, sum_add_distrib]
  exact congrArg (hNorm q + tailNorm q + ·) sum_comm

theorem power_sum (hy : admissible Y) (q r : ℕ) :
    0 ≤ yNorm q r + 2 * pairs (power q Y r) :=
  have hs (i j : Label) : power q Y r i j = power q Y r j i :=
    sum_congr rfl fun k _ => by
      rw [real_inner_comm, mul_comm (y (cls q i) k r) (y (cls q j) k r)]
  have hd (i : Label) : power q Y r i i = ∑ k ∈ range 5, y (cls q i) k r ^ 2 := by
    simp [power, hy.2, leg_one, sq]
  have hz : 0 ≤ ∑ i, ∑ j, power q Y r i j :=
    let f := fun i j k => y (cls q i) k r * y (cls q j) k r * leg (k+1) ⟪Y i,Y j⟫
    calc
      _ ≤ ∑ k ∈ range 5, ∑ i, ∑ j, f i j k :=
        sum_nonneg fun k hk => zonal_nonneg hy (k := k+1) (by have := mem_range.mp hk; omega) _
      _ = ∑ i, ∑ k ∈ range 5, ∑ j, f i j k := sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  by simpa only [split_sum _ hs, hd, yNorm] using! hz

theorem corr_sum (q : ℕ) (Y : Config) :
    pairs (fun i j => corr q Y i j + corr q Y j i) =
      ∑ i, ∑ r ∈ range 16, h (cls q i) r * Scalar.Z q Y i r := by
  rw [directed_sum (corr q Y)]
  simp only [corr, Scalar.Z, mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem square_sum (q : ℕ) (Y : Config) :
    0 ≤ Scalar.rooted q Y + hNorm q + 2 * pairs (fun i j => corr q Y i j + corr q Y j i) := by
  rw [corr_sum q]
  simp only [Scalar.rooted, hNorm, mul_sum, ← sum_add_distrib]
  exact sum_nonneg fun i _ => sum_nonneg fun r _ =>
    by linarith only [sq_nonneg (Scalar.Z q Y i r + h (cls q i) r)]

theorem pair_sum (f : ℕ → Pairs) (n : ℕ) :
    pairs (fun i j => ∑ r ∈ range n, 2 * f r i j) = ∑ r ∈ range n, 2 * pairs (f r) :=
  by
    induction n with
    | zero => simp [pairs]
    | succ n ih => simp only [sum_range_succ, pairs_add, ih, pairs_scale]

theorem fee_bound (hy : admissible Y) (q : ℕ) :
    0 ≤ Scalar.rooted q Y + pairs (fee q Y) := by
  have hz := sum_nonneg (s := range 4) (fun r _ => power_sum hy q r)
  have ht : 0 ≤ tailNorm q := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hp := square_sum q Y
  rw [pairs_add] at hp
  rw [sum_add_distrib] at hz
  unfold fee
  simp only [pairs_add, pairs_scale, equal_charge, diag_sum, pair_sum]
  linarith only [hp, hz, ht]

theorem estimate {q : ℕ} {U : ℝ} (hy : admissible Y) (hs : Scalar.Spectral Y q U) :
    Scalar.base U + pairs (price q Y) ≤ energy Y - U := by
  unfold price
  rw [pairs_sub]
  unfold Scalar.Spectral at hs
  linarith only [hs, fee_bound hy q]

end T22.Rank.Aug
