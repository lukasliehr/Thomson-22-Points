import T22.MomentContext

/-! Event coordinates. Each unrestricted moment uses the source's pair
window. Conditional ones may instead be expressed on a live piece of
that edge. Empty events contribute zero, even if their interval is
disjoint from the input. -/
noncomputable section
namespace T22.Moment.Marked
open Endgame Census Strong DrawingCounts Rank.Labels
open scoped RealInnerProductSpace Classical

inductive Window where
  | main | raw | inserted | contact | once | twice

def broad : Box := ⟨0.334978,0.475,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def narrow : Box := ⟨0.475,0.795,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def oneLost : Box := ⟨0.515,0.795,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def twoLost : Box := ⟨0.626,0.795,0,by norm_num,by norm_num,by norm_num,by norm_num⟩

structure Axis where
  i : Vertex
  j : Vertex
  lt : i < j
  degree : ℕ
  which : Window

def Axis.coord (a : Axis) (w : ℕ) : Coordinate :=
  ⟨a.i,a.j,match a.which with
    | .main => some (Interval.span w a.i a.j)
    | .raw => none
    | .inserted => some broad
    | .contact => some narrow
    | .once => some oneLost
    | .twice => some twoLost, a.degree⟩

def Axis.live (a : Axis) (Y : Config) : Prop :=
  match a.which with
  | .main | .raw => True
  | .inserted => 0.334978 ≤ ⟪Y a.i,Y a.j⟫ ∧ ⟪Y a.i,Y a.j⟫ < 0.475
  | .contact => 0.475 ≤ ⟪Y a.i,Y a.j⟫
  | .once => 0.475 ≤ ⟪Y a.i,Y a.j⟫ ∧ common Y a.i a.j ≤ 1
  | .twice => 0.475 ≤ ⟪Y a.i,Y a.j⟫ ∧ common Y a.i a.j = 0

structure Setup (Y : Config) (q w : ℕ) : Prop extends Context Y q where
  domain : Covered (Interval.span w) Y

variable {Y : Config} {q w : ℕ} {i j k l : Vertex}

theorem Setup.inner_le (s : Setup Y q w) (i j : Vertex) : |⟪Y i,Y j⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans_eq (by simp only [s.s.minimal.1.2,one_mul])

theorem Axis.fits (s : Setup Y q w) (a : Axis) (h : a.live Y) : (a.coord w).Fits Y :=
  have hi := s.s.cap _ _ a.lt.ne
  by
    cases k : a.which <;> simp only [live,k] at h
    all_goals simp only [coord,k,Coordinate.Fits,Option.elim]
    · exact s.domain _ _ a.lt
    · exact s.inner_le _ _
    · exact ⟨h.1,h.2.le⟩
    · exact ⟨h,hi⟩
    · exact ⟨(s.c.gaps.single_rim (mem_neighbors.mpr ⟨a.lt.ne.symm,h.1⟩) h.2).le,hi⟩
    · exact ⟨(s.c.gaps.double_rim (mem_neighbors.mpr ⟨a.lt.ne.symm,h.1⟩) h.2).le,hi⟩

structure Monomial where
  event : Config → Bool
  axes : List Axis

def Monomial.term (t : Monomial) (w : ℕ) : Term :=
  ⟨fun Y => t.event Y && t.axes.all (fun a => decide (a.live Y)),t.axes.map (·.coord w)⟩

theorem Monomial.fits (s : Setup Y q w) (t : Monomial)
    (he : (t.term w).event Y = true) :
    ∀ c ∈ (t.term w).axes, c.Fits Y :=
  have hl := (Bool.and_eq_true _ _).mp he
  fun _ h =>
    let ⟨a,ha,e⟩ := List.mem_map.mp h
    e ▸ a.fits s (of_decide_eq_true (List.all_eq_true.mp hl.2 a ha))

theorem Setup.total_upper (s : Setup Y q w) :
    (∑ i, (Price.actual Y q i).card) ≤ 12 :=
  (Finset.sum_congr rfl fun i _ => Price.actual_size s.s i).trans_le s.c.ends

theorem Setup.total_lower (s : Setup Y q w) :
    2 ≤ ∑ i, (Price.actual Y q i).card :=
  Price.ends_lower s.weak

theorem Setup.separate (s : Setup Y q w) (i : Vertex) :
    (Price.actual Y q i).card + 4 ≤ Rank.degree q i :=
  have h := s.s.lower i
  have hh := (s.s.deg i).1
  have he := Price.actual_size s.s i
  by omega

end T22.Moment.Marked
