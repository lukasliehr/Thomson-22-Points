import T22.MomentReuse
import T22.PricePaths

/-! Exact domains for pair moments. All mesh-edge lower endpoints are
expressed in millionths, all upper endpoints in thousandths. The two
path cases store the sum of the guaranteed lower products along one
or two distinct paths. -/
noncomputable section
namespace T22.Moment.Interval
open Census Endgame Rank.Labels Finset
open scoped RealInnerProductSpace

structure Band where
  n : ℕ
  p : ℕ
  u : ℕ
  z : ℕ

def Band.lo (b : Band) : ℝ :=
  if b.n = 3 then b.p / 1000000 else Price.pathMin b.n (b.p / 2000000)

def Band.hi (b : Band) : ℝ := b.u / 1000
def Band.c (b : Band) : ℝ := b.z / 10^19

structure Correct (b : Band) : Prop where
  lt : b.lo < b.hi
  below : b.hi < 1
  rounded : (2-b.lo-b.hi) * b.c^2 ≤ 1

structure Entry where
  band : Band
  valid : Correct band

def Entry.box (e : Entry) : Box :=
  ⟨e.band.lo,e.band.hi,e.band.c,e.valid.lt,e.valid.below,
    div_nonneg (Nat.cast_nonneg _) (by norm_num),e.valid.rounded⟩

variable {Y : Config} {q : ℕ} {i j k l : Vertex}

theorem triangle_rim (s : State Y q) (hg : Drawing.Gaps Y)
    (ij : edge q i j = true) (ik : edge q i k = true) (jk : edge q j k = true)
    (hi : ⟪Y i,Y j⟫ < 0.475) : 0.515 ≤ ⟪Y i,Y k⟫ :=
  have e : j ∈ Price.lostSet q (Price.actual Y q) i k :=
    Price.mem_lost.mpr ⟨(Rank.edge_swap _ _ _).trans ij,jk,
      Or.inl (Price.reverse.mpr (Price.inserted.mpr ⟨ij,hi⟩))⟩
  have h1 : 0 < Price.lost q (Price.actual Y q) i k := card_pos.mpr ⟨j,e⟩
  have h2 := Price.lost_eq s i k
  have h3 : Rank.common q i k = 2 :=
    (lt_or_gt_of_ne (Price.different ik)).elim (s.adj i k · ik)
      (fun h => (Rank.common_swap q i k).trans (s.adj k i h ((Rank.edge_swap _ _ _).trans ik)))
  (hg.single_rim (DrawingCounts.mem_neighbors.mpr ⟨(Price.different ik).symm,
     s.independent i j k ij ik jk hi⟩) (by omega)).le

theorem triangle_sum (s : State Y q) (hg : Drawing.Gaps Y)
    (ik : edge q i k = true) (il : edge q i l = true) (kl : edge q k l = true) :
    0.849978 ≤ ⟪Y i,Y k⟫ + ⟪Y i,Y l⟫ :=
  if a : ⟪Y i,Y k⟫ < 0.475 then
    by linarith only [s.edgeLo i k ik,triangle_rim s hg ik il kl a]
  else if b : ⟪Y i,Y l⟫ < 0.475 then
    by linarith only [s.edgeLo i l il,triangle_rim s hg il ik ((Rank.edge_swap _ _ _).trans kl) b]
  else by linarith only [a,b]

theorem one_path (s : State Y q) (p : ℕ)
    (h : (p:ℝ)/1000000 ≤ ⟪Y i,Y k⟫ + ⟪Y j,Y k⟫) :
    Price.pathMin 1 (p / 2000000) ≤ ⟪Y i,Y j⟫ :=
  have e : 2*((p:ℝ)/2000000) ≤ ⟪Y i + Y j, ∑ u ∈ ({k} : Finset Vertex), Y u⟫ :=
    by simpa only [sum_singleton,inner_add_left,show 2*((p:ℝ)/2000000) = p / 1000000 by ring] using h
  by simpa only [card_singleton] using! Price.path_estimate s _ _ (by positivity) e

theorem two_paths (s : State Y q) (p : ℕ) (ne : k ≠ l)
    (h : (p:ℝ)/1000000 ≤ (⟪Y i,Y k⟫ + ⟪Y j,Y k⟫) + (⟪Y i,Y l⟫ + ⟪Y j,Y l⟫)) :
    Price.pathMin 2 (p / 2000000) ≤ ⟪Y i,Y j⟫ :=
  have e : 2*((p:ℝ)/2000000) ≤ ⟪Y i + Y j, ∑ u ∈ ({k,l} : Finset Vertex), Y u⟫ :=
    by simpa [ne,inner_add_left,inner_add_right,show 2*((p:ℝ)/2000000) = p / 1000000 by ring] using h
  by simpa [ne] using! Price.path_estimate s _ _ (by positivity) e

theorem nonedge_bound (s : State Y q) (hg : Drawing.Gaps Y) (lt : i < j)
    (he : edge q i j = false) (u : ℕ)
    (h : u = 475 ∨ (u = 435 ∧ DrawingCounts.common Y i j ≤ 1) ∨
      (u = 115 ∧ DrawingCounts.common Y i j = 0)) : ⟪Y i,Y j⟫ ≤ u / 1000 :=
  have hu := s.nonedge i j lt he
  h.elim (fun a => by norm_num [a]; linarith) (fun h' =>
    h'.elim (fun ⟨a,hc⟩ =>
      have h₁ : ⟪Y i,Y j⟫ < 0.435 := lt_of_not_ge fun hl =>
        (by decide : ¬ 2 ≤ 1) ((hg.two i j lt.ne ⟨hl,hu.trans (by norm_num)⟩).trans hc)
      by norm_num [a]; linarith)
    (fun ⟨a,hc⟩ =>
      have h₁ : ⟪Y i,Y j⟫ < 0.115 := lt_of_not_ge fun hl =>
        (by decide : ¬ 1 ≤ 0) ((hg.one i j lt.ne ⟨hl,hu.trans (by norm_num)⟩).trans hc.le)
      by norm_num [a]; linarith))

end T22.Moment.Interval
