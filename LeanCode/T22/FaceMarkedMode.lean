import T22.RankMarkedPair
import T22.LocalRimTransfer
import T22.FaceMarkedFloor

/-! Pair regions for marked drawings. The product band comes from the
pointwise test. A mesh edge has one of four narrower intervals. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

open Rank.Labels Moment.Marked
namespace Piece
variable {Y : Config} {q w : ℕ} {i j : Label}

def mode (Y : Config) (q : ℕ) (i j : Label) : ℕ :=
  if j ∈ Price.actual Y q i then 3 else Price.lost q (Price.actual Y q) i j

theorem common (hs : Census.State Y q) (h : i < j) (e : edge q i j = true) :
    Price.lost q (Price.actual Y q) i j + DrawingCounts.common Y i j = 2 :=
  (Price.lost_eq hs i j).trans (hs.adj i j h e)

theorem weak (hs : Census.State Y q) (h : i < j) (e : edge q i j = true) :
    mode Y q i j = 3 ↔ j ∈ Price.actual Y q i := by
  have z := common hs h e
  unfold mode
  split <;> simp_all;omega

def lo : ℕ → ℕ
  | 1 => 515000
  | 2 => 626000
  | 3 => 334978
  | _ => 475000

def hi (k : ℕ) : ℕ := if k = 3 then 475000 else 795000

def window : ℕ → Span
  | 1 => ⟨0.515,0.795,by norm_num⟩
  | 2 => ⟨0.626,0.795,by norm_num⟩
  | 3 => ⟨0.334978,0.475,by norm_num⟩
  | _ => ⟨0.475,0.795,by norm_num⟩

theorem inside (s : Setup Y q w) (h : i < j) (e : edge q i j = true) :
    let T := window (mode Y q i j)
    ⟪Y i,Y j⟫ ∈ Set.Icc T.lo T.hi := by
  have H := s.s.cap i j h.ne
  by_cases u : j ∈ Price.actual Y q i
  · rw [(weak s.s h e).mpr u]
    exact ⟨s.s.edgeLo i j e,(Price.inserted.mp u).2.le⟩
  have hh : 0.475 ≤ ⟪Y i,Y j⟫ :=
    le_of_not_gt fun t => u (Price.inserted.mpr ⟨e,t⟩)
  have edgeY : Drawing.Adj Y i j := DrawingCounts.mem_neighbors.mpr ⟨h.ne.symm,hh⟩
  have z := common s.s h e
  unfold mode
  rw [if_neg u]
  have bound : Price.lost q (Price.actual Y q) i j ≤ 2 := by omega
  interval_cases k : Price.lost q (Price.actual Y q) i j
  · exact ⟨hh,H⟩
  · exact ⟨(s.c.gaps.single_rim edgeY (by omega)).le,H⟩
  · exact ⟨(s.c.gaps.double_rim edgeY (by omega)).le,H⟩

def localCoord (k : ℕ) (t : Entry) : Entry :=
  (((integer 2000000).times t).minus (integer (lo k + hi k))).times (rat 1 (hi k - lo k))

def rescale (k : ℕ) (t : Poly) : Poly :=
  ((2000000:Poly) * t - C (((lo k:ℝ)+hi k))) * C (((hi k - lo k : ℕ):ℝ)⁻¹)

theorem gap : ∀ k, lo k < hi k
  | 0|1|2|3|_+4 => by simp [lo,hi]

theorem rescale_eq {k : ℕ} {p : Poly} {x : Entry} (h : Models pairLayout x p) :
    Models pairLayout (localCoord k x) (rescale k p) :=
  ((((Models.integer 2000000).times h).minus (Models.integer (lo k + hi k))).times
    (Models.rat 1 _ (Nat.sub_pos_of_lt (gap k)))).congr (by
      simp only [rescale,Nat.cast_ofNat,Int.cast_one,one_div,Nat.cast_add,map_add,map_natCast])

theorem endpoints : ∀ k, (lo k:ℝ) = 1000000 * (window k).lo ∧
    (hi k:ℝ) = 1000000 * (window k).hi
  | 0|1|2|3 => by norm_num [window,lo,hi]
  | n+4 => by
    unfold hi
    rw [if_neg (by omega : n+4 ≠ 3)]
    change ((475000:ℕ):ℝ) = 1000000 * (window 0).lo ∧ ((795000:ℕ):ℝ) = 1000000 * (window 0).hi
    norm_num [window]

theorem ev_rescale (x : Vector3) (p : Poly) (k : ℕ) :
    eval x (rescale k p) = (window k).coord (eval x p) := by
  simp only [rescale,map_mul,map_sub,map_ofNat,eval_C,Nat.cast_sub (gap k).le,
    (endpoints k).1,(endpoints k).2,Span.coord]
  rw [← mul_sub,mul_inv]
  ring

def arg (refine : Bool) (w : ℕ) (i j : Label) (k : ℕ) : Entry :=
  if refine then localCoord k (point w i j) else variableAt pairLayout 0

def expr (refine : Bool) (w : ℕ) (i j : Label) (k : ℕ) : Poly :=
  if refine then rescale k ((segment w i j).affine 0) else X 0

theorem arg_eq (refine : Bool) (w : ℕ) (i j : Label) (k : ℕ) :
    Models pairLayout (arg refine w i j k) (expr refine w i j k) := by
  unfold arg expr
  split
  · exact rescale_eq (point_eq _ _ _)
  · exact Models.variableAt _

def coords (w : ℕ) (Y : Config) (i j : Label) : Vector3 :=
  fun _ => (segment w i j).coord ⟪Y i,Y j⟫

theorem cube (s : Setup Y q w) (h : i < j) : Cube (coords w Y i j) :=
  fun _ => (segment w i j).cube (s.domain i j h)

theorem point_value (w : ℕ) (Y : Config) (i j : Label) :
    eval (coords w Y i j) ((segment w i j).affine 0) = ⟪Y i,Y j⟫ :=
  (segment w i j).eval_affine rfl

theorem bounded (s : Setup Y q w) (h : i < j) (r : Bool)
    (p : r = true → edge q i j = true) :
    |eval (coords w Y i j) (expr r w i j (mode Y q i j))| ≤ 1 := by
  unfold expr
  split
  · rename_i u
    rw [ev_rescale,point_value]
    exact (window _).cube (inside s h (p u))
  · rw [eval_X];exact cube s h _

end Piece
end T22.Labelled.Seal.Marked
