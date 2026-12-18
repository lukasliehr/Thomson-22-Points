import T22.FaceCertified
import T22.Stationary

/-! A15–A18. A common interface for the numerical inequalities and the
geometric construction. The two remaining groups of inputs are explicit. -/
noncomputable section
open Finset T22.DrawingCounts
open scoped RealInnerProductSpace
namespace T22.Drawing

def OnArc (a b z : V) : Prop :=
  ‖z‖ = 1 ∧ ∃ t r : ℝ, 0 < t ∧ t < 1 ∧ 0 < r ∧ r • z = t • a + (1-t) • b

def NoCross (Y : Config) (l : ℝ) :=
  ∀ i j k m, i ≠ j → i ≠ k → i ≠ m → j ≠ k → j ≠ m → k ≠ m →
    l ≤ ⟪Y i,Y j⟫ → l ≤ ⟪Y k,Y m⟫ →
    ∀ z, OnArc (Y i) (Y j) z → OnArc (Y k) (Y m) z → False

def Cover (Y : Config) := ∀ x : V, ‖x‖ = 1 → ∃ i, 0.817 < ⟪x,Y i⟫

def Clear (Y : Config) :=
  ∀ (f : Fin 3 → Label) (k : Label), (∀ j, f j ≠ k) → Corners (Y ∘ f) 0.475 →
    Ray (Y ∘ f) (Y k) → False

def Thin (Y : Config) :=
  ∀ (f : Fin 3 → Label) (i j : Label), (∀ a, f a ≠ i) → (∀ a, f a ≠ j) →
    Corners (Y ∘ f) 0.334978 → Ray (Y ∘ f) (Y i) → Ray (Y ∘ f) (Y j) → i = j

theorem clear {Y : Config} (ha : admissible Y) (g : Gaps Y) : Clear Y :=
  fun _ k h c w => w.empty_contact c (ha.2 k) fun i => (g.cap _ _ (h i)).le

theorem thin {Y : Config} (ha : admissible Y) (g : Gaps Y) : Thin Y :=
  fun _ i j hi hj c w v => Classical.byContradiction fun ne =>
    w.unique_inside v c (ha.2 i) (ha.2 j) (fun k => (g.cap _ _ (hi k)).le)
      (fun k => (g.cap _ _ (hj k)).le) (g.cap _ _ ne).le

/-- Data from C06–C08. Each affine count row includes the exact measured
losses and all four multiplicities in its statement. -/
structure Numerical (Y : Config) : Prop where
  gaps : Gaps Y
  crossing : NoCross Y 0.470
  poles : PoleTests Y
  seven {m f : ℕ} {M : Map (Fin m) (Fin f)} (h : Contacts Y M) (fac : Facial Y M)
    (i : Label) : h.atlas.degree i = 7 → 6 ≤ (h.atlas.sectors i).card
  counts {m f : ℕ} {M : Map (Fin m) (Fin f)} (h : Contacts Y M) (hd : Degrees Y)
    (K : Fan M) (fac : Facial Y M) : CountSums (stats h hd K)
  hole (x : V) : ‖x‖ = 1 → (∀ i, ⟪x,Y i⟫ ≤ 0.817) → 185.2887219475 < energy Y

def Tests (Y : Config) :=
  admissible Y → Stationary Y → energy Y ≤ 185.28753615 → Numerical Y

theorem Numerical.cover {Y : Config} (tests : Numerical Y) (hu : energy Y ≤ 185.28753615) :
    Cover Y :=
  fun x hx => Classical.byContradiction fun hn =>
    have h := tests.hole x hx fun i => le_of_not_gt fun e => hn ⟨i,e⟩
    by linarith only [h,hu]

theorem Numerical.noncrossing {Y : Config} (tests : Numerical Y) : NoCross Y 0.475 :=
  fun i j k l a b c d e f h₁ h₂ =>
    tests.crossing i j k l a b c d e f
      (le_trans (by norm_num) h₁) (le_trans (by norm_num) h₂)

/-- A rotation system for the short-arc drawing and its local geometric data.
The fan laws are the two local identities used to derive Euler's formula.
Resolve asks for one suitable diagonal in a remaining quadrilateral. -/
structure Layout (Y : Config) where
  m : ℕ
  f : ℕ
  M : Map (Fin m) (Fin f)
  h : Contacts Y M
  K : Fan M
  fac : Facial Y M
  six (i : Label) : h.atlas.degree i = 6 → 3 ≤ (h.atlas.sectors i).card
  heights : TrianglesHigh Y
  diagonal (hd : Degrees Y) (hr : Reduced (stats h hd K)) : Resolve Y h.atlas

def Geometry (Y : Config) :=
  admissible Y → Gaps Y → Degrees Y → NoCross Y 0.475 → Cover Y → Clear Y → Thin Y →
    Nonempty (Layout Y)


structure Budget (Y : Config) (T : Atlas) : Prop where
  upper (i : Label) : degree Y i ≤ 7
  ends : (∑ i, (T.degree i - degree Y i)) ≤ 12
  defect : nDeg Y 4 + nDeg Y 7 ≤ 5
  near : (∑ i, (T.degree i - degree Y i)) ≤ 2 → nDeg Y 4 + nDeg Y 7 ≤ 4
  localBound (i : Label) : T.degree i - degree Y i ≤ degree Y i
  six (i : Label) : degree Y i = 6 → T.degree i - degree Y i ≤ 3
  seven (i : Label) : degree Y i = 7 → T.degree i - degree Y i ≤ 1

theorem Layout.budget {Y : Config} (a : Layout Y) {T : Atlas} {d : ℕ}
    (r : Completed a.h T d) (hd : Degrees Y) (hr : Reduced (stats a.h hd a.K))
    (sec : Sectors a.h.atlas) : Budget Y T :=
  have hsub (i) : T.degree i - degree Y i = (T.added a.h.atlas i).card :=
    by have := r.degree_count i; omega
  have hp : (∑ i, (T.degree i - degree Y i)) = 2*d :=
    (sum_congr rfl fun i _ => hsub i).trans r.path.total
  have hf : d + a.m = 60 := by simpa using r.edges
  have he : (stats a.h hd a.K).edges = a.m := Fintype.card_fin a.m
  have hi := r.insertions
  have hsize (i) : T.degree i - degree Y i + (a.h.atlas.sectors i).card ≤ degree Y i :=
    have hreg := a.h.regular hd a.K hr a.fac
    (congrArg (· + _) (hsub i)).trans_le
      ((r.path.bound r.sphere.toRegular r.triangles hreg i).trans (a.h.atlas_degree i).le)
  ⟨hd.upper, by omega, hr.maxDefect, fun _ => hr.nearFull (by omega),
    fun i => le_trans (Nat.le_add_right _ _) (hsize i),
    fun i e =>
      have := hsize i
      have := a.six i ((a.h.atlas_degree i).trans e)
      by omega,
    fun i e =>
      have := hsize i
      have := sec.seven i ((a.h.atlas_degree i).trans e)
      by omega⟩

theorem completed_budget {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (tests : Tests Y) (geom : Geometry Y) :
    ∃ (q : ℕ) (T : Atlas), Eligible T q ∧ Certified Y T q ∧ Budget Y T :=
  have c := tests ha hs hu
  have hd := valid_degrees c.poles hu
  have ⟨a⟩ := geom ha c.gaps hd c.noncrossing (c.cover hu) (clear ha c.gaps) (thin ha c.gaps)
  have sec : Sectors a.h.atlas := ⟨fun i e => le_trans (by decide : 2 ≤ 3) (a.six i e),c.seven a.h a.fac⟩
  have hr := DrawingCounts.reduce hd _ hu (c.counts a.h hd a.K a.fac) (a.h.edge_common a.fac)
  have reg := a.h.regular hd a.K hr a.fac
  have ⟨T,_,r,st⟩ := a.h.supported_completion hd a.K hr a.fac (a.diagonal hd hr)
  ⟨code T,T,r.eligible reg hd sec hr.maxDefect,r.certify st a.heights ha reg hd sec c.gaps,a.budget r hd hr sec⟩

theorem completed_certified {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (tests : Tests Y) (geom : Geometry Y) :
    ∃ (q : ℕ) (T : Atlas), Eligible T q ∧ Certified Y T q :=
  have ⟨q,T,he,hc,_⟩ := completed_budget ha hs hu tests geom
  ⟨q,T,he,hc⟩

theorem completed_mesh {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (tests : Tests Y) (geom : Geometry Y) :
    ∃ (q : ℕ) (T : Atlas), Eligible T q ∧ Rank.Mesh Y q :=
  have ⟨q,T,he,hc⟩ := completed_certified ha hs hu tests geom
  ⟨q,T,he,hc.toMesh⟩

end T22.Drawing
