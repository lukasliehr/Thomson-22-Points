import T22.RankShift

/-! Sound screening rules for individual graphs. The graph census and
the remaining geometric and interval obligations are separate inputs. -/
noncomputable section
namespace T22.Rank

/-- The first, second and all-contact rank tests use independent scales.
The certified upper triangle contains a support for each indicated pair. -/
inductive Screen (Y : Config) (U : ℝ) : Prop
  | scalar (q : ℕ) (mesh : Mesh Y q) (hu : U ≤ 18528753615/100000000)
      (triple : Scalar.Spectral Y q U) (test : 0 < Scalar.net q)
  | matrix (w : Witness) (α : ℝ) (p : Pairs) (ha : 0 < α)
      (floor : supportUnit * w.base + pairs p ≤ α * (energy Y - U))
      (lines : supports Y w.realZ p w.support) (test : w.check = true)
  | zonal {L : ℕ} (F : Factors L) (hL : L ≤ 8) (m : Pairs)
      (lines : ∀ i j, i < j → m i j ≤ ‖Y i - Y j‖⁻¹ - 2 * charge F Y i j / 2^30)
      (test : U + (traceZ F : ℝ)/2^30 < pairs m)

theorem Screen.exclude {Y : Config} {U : ℝ} (hy : admissible Y) (h : Screen Y U) :
    U < energy Y :=
  match h with
  | .scalar _ mesh hu triple test =>
    Scalar.exclude hy mesh hu (Scalar.shift hy mesh.toValidCounts triple) test
  | .matrix w _ _ ha floor lines test =>
    w.exclusion ha (Witness.check_sound test) hy floor lines
  | .zonal F hL m lines test =>
    have hp : pairs m ≤ energy Y - (2 / 2^30) * pairs (charge F Y) := by
      change _ ≤ pairs (fun i j => ‖Y i - Y j‖⁻¹) - _
      rw [← pairs_scale, ← pairs_sub]
      exact pairs_mono fun i j hij => (lines i j hij).trans_eq (by ring)
    by linarith only [hp, test, zonal_trace F hy hL]

end T22.Rank
