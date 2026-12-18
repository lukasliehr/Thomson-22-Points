import T22.RankTiltPass
import T22.RankFour

/-! Arbitrary vertex corrections plus the three-dimensional trace
bound give a strict energy test with no marking conditions. -/
noncomputable section
namespace T22.Rank.Direct.Tilted
open CAP Census Finset
open scoped RealInnerProductSpace
set_option exponentiation.threshold 20000

theorem new_base : RoundedBase 760 (-11953486753463) := by unfold RoundedBase; decide +kernel

theorem assign_lt {q : ℕ} (h : ValidCounts q) (x : ℕ) (i : Label) : assign q x i < 28 :=
  have hv := h.deg i
  have hw := choose_lt x i
  by unfold assign; omega

def p (q : ℕ) (l : ℕ) (Y : Config) (i j : Label) :=
  760*(Scalar.origin q Y i j - Tilt.fee (assign q l) q Y i j)

theorem price_swap (v : Scalar.Kind) (i j : ℕ) (t : ℝ) :
    Site.price Tilt.siteData v i j t = Site.price Tilt.siteData v j i t := by
  simp only [Tilt.price_eq, Tilt.adjusted,
    add_comm (Tilt.siteData.corrValue v.e i _) (Tilt.siteData.corrValue v.e j _),
    add_comm (Tilt.siteData.diagValue i) (Tilt.siteData.diagValue j), Tilt.zone_swap i j]

theorem price_target (q x : ℕ) (Y : Config) (i j : Label) :
    760*amount (desc q x i j) ⟪Y i,Y j⟫ = p q x Y i j :=
  have hv : amount (desc q x i j) ⟪Y i,Y j⟫ =
      Site.price Tilt.siteData (kind q i j) (assign q x i) (assign q x j) ⟪Y i,Y j⟫ / 250 :=
    if h : degree q i ≤ degree q j then
      by simp only [amount,desc,if_pos h,assign,kind,min_eq_left h,max_eq_right h]
    else
      have e := le_of_not_ge h
      by
        rw [price_swap _ (assign q x i) (assign q x j)]
        simp only [amount,desc,if_neg h,assign,kind,min_eq_right e,max_eq_left e]
  by
    rw [hv]
    simp only [Tilt.price_eq,Tilt.adjusted,p,Scalar.origin,kind,Tilt.fee,Tilt.corr,Tilt.diag,Tilt.zone,
      edge_swap q j i, real_inner_comm (Y i) (Y j)]
    ring

theorem estimate {Y : Config} {q : ℕ} (hy : State Y q) (l : ℕ) :
    760 * Scalar.base ceiling + pairs (p q l Y) ≤ 760 * (energy Y - ceiling) :=
  have hs := rank_spectral hy ceiling
  have hd := Tilt.fee_bound hy.minimal.1 (fun i => assign_lt hy.toValidCounts l i)
    (q := q)
  by
    unfold p
    rw [pairs_scale,pairs_sub]
    unfold Scalar.Spectral at hs
    linarith only [hs,hd]

def Envelope :=
  ∀ k : Kind, k.v.valid → present k.v.key = true →
    k.u < 4 → k.w < 4 → guarantee k 760 (select (loc k))

variable {Y : Config} {r : Ticket} {l : ℕ}

theorem desc_shape (q l : ℕ) (i j : Label) :
    (desc q l i j).v = kind q i j ∧ (desc q l i j).u < 4 ∧ (desc q l i j).w < 4 := by
  unfold desc
  split <;> exact ⟨rfl,choose_lt _ _,choose_lt _ _⟩

theorem support_bound (h : Envelope) (hy : State Y r.graph) (hc : check r l = true) :
    supports Y (Z r.factor) (p r.graph l Y) (paid r l) :=
  let ⟨hv,_,hg,hr,_⟩ := decode hc
  fun i j ij =>
    have d := desc_shape r.graph l i j
    have hz : Z r.factor i j = ((value r.factor i j : ℝ)-Bin.biasZ) / 2^24 := by
      rw [z_digit, ← slopes_eq hv, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,unit]
      ring
    have ht := h (desc r.graph l i j) (d.1.symm ▸ kind_valid hy.toValidCounts ij)
      (d.1.symm ▸ permitted_pair hg hr i j ij) d.2.1 d.2.2 _
      (d.1.symm ▸ kind_contains hy.minimal.1 hy.toMesh ij)
      _ (value_lt hv i j) (hint r.hint i j) ((slot_lt 7 r.hint (addr i j)).trans (by decide))
    by simpa only [support, paid, price, Curve.get, hz, gram_apply, Nat.cast_ofNat, price_target]
      using! ht

end T22.Rank.Direct.Tilted
