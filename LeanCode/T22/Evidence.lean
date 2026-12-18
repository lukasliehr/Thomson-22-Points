import T22.ReferenceCase
import T22.FaceComplete
import T22.PriceRelabel
import T22.LocalMeshCount
import T22.LocalStrongClose
import T22.MomentMarkClosure
import T22.SieveLink
import T22.RankFour
import T22.Pools
import T22.Transport

/-! Statements used to classify a minimizer. All configurations, graph
words and permutations are shared across adjacent stages. The direct
checks and the resulting record are assembled separately. -/
noncomputable section
namespace T22.Census
open Drawing
open Split.Layers (Stack relation)

/-- Ordered comparisons with a nonempty set of inserted edges. -/
def WeakBounds : Prop := ∀ (Y : Config) (q : ℕ),
    State Y q → Price.Compatible Y q → Price.Fan Y q →
    ¬Full Y q → weak.has q →
    (∀ r, q ≠ weak.row (index r)) →
    Three.ThreeBound Y → Price.MeshGate.Eligible 3 q →
    (∑ i, (Price.actual Y q i).card) ≤ 10 → ceiling < energy Y

structure Certificates : Prop where
  contacts : ∀ Y : Config, Tests Y
  contactCount : ∀ {Y : Config}, admissible Y → Stationary Y → energy Y ≤ 185.28753615 →
    Numerical Y → DrawingCounts.nDeg Y 4 + DrawingCounts.nDeg Y 7 ≤ 3
  degreeCap : ∀ {Y : Config} {T : Atlas} {q : ℕ}, State Y q → Eligible T q →
    Certified Y T q → Budget Y T → Signed Y T → ∀ i, T.degree i ≤ 7
  degreeCount : ∀ {Y : Config} {T : Atlas} {q : ℕ}, State Y q → Eligible T q →
    Certified Y T q → Budget Y T → Signed Y T →
    T.fours + (Finset.univ.filter fun i => T.degree i = 7).card ≤ 3
  inserted : ∀ {Y : Config} {T : Atlas} {q g : ℕ} {σ : Equiv.Perm (Fin 22)},
    State Y q → Eligible T q → Certified Y T q → Budget Y T → Signed Y T →
    Iso q g σ → (∑ i, (Price.actual (Y ∘ σ) g i).card) ≤ 10
  census : ∀ (T : Atlas) (q : ℕ), Eligible T q → Stack 22 (relation T) →
    (∀ i, T.degree i ≤ 7) → T.fours ≤ 3 →
    T.fours + (Finset.univ.filter fun i => T.degree i = 7).card ≤ 3 →
    Rank.Scalar.net q ≤ 0 → ∃ g, afterScalar g ∧ ∃ σ, Iso q g σ
  first : ∀ {Y : Config} {q : ℕ}, State Y q → Price.MeshGate.Eligible 3 q →
    afterScalar q → residual.has q
  second : ∀ {Y : Config} {q : ℕ}, State Y q → Price.Compatible Y q →
    Price.MeshGate.Eligible 3 q → residual.has q → split.has q
  direct : ∀ {Y : Config} {q : ℕ}, State Y q → Price.Compatible Y q → ¬Full Y q →
    Price.MeshGate.Eligible 3 q → split.has q → weak.has q
  marked : Moment.Marked.AllSolved
  weakBounds : WeakBounds
  allContact : ∀ {Y : Config} {q : ℕ}, State Y q → Full Y q → NoCross Y 0.470 →
    Price.MeshGate.Eligible 3 q → split.has q → q ≠ split.row 63626 → fullLeft.has q
  forest : ∀ {Y : Config} {q : ℕ}, State Y q → Price.Compatible Y q →
    Full Y q → Packed.Bern.Nonedges Y q → fullLeft.has q → sieve.has q
  exception : Row47
  strong : Strong.Inputs
  comparison : PenaltyClaim

end T22.Census
