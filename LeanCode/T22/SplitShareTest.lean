import T22.SplitStable

/-! One old contraction covers several subdivisions whenever the
affected label set misses both witness rows and both possible
pivots have higher valence. The two possible orientations of a
crossing edge use the same mask. -/
noncomputable section
namespace T22.Split.Sharing
open Layers Stars CAP T22.Rank.Labels

def hint (u k : ℕ) := vertex (val u (5+k))

def quality (t : Table) (x y a b w : Vertex) :=
  corners t x y a b && noSquare t x y a b w && Nat.beq (population (t x)) 4

def shade (q : ℕ) (i j x y : Vertex) :=
  Nat.beq (Nat.land (wing q i j) (Nat.lor (bitAt x.val) (bitAt y.val))) 0 &&
    Nat.blt (population (parent q y))
      (min (population (parent q i)) (population (parent q j)))

def attempt (q m u : ℕ) (sat : Bool) (s t : ℕ) :=
  let i := neighbor u s
  let j := neighbor u t
  !eligible q m sat (center u) i j || shade q i j (hint u 0) (hint u 1)

def checked (q m u : ℕ) (sat : Bool) :=
  let r := parent q (center u)
  let f := attempt q m u sat
  Nat.beq (population r) 4 && included r (Rect.label4 u) &&
    quality (parent q) (hint u 0) (hint u 1) (hint u 2) (hint u 3) (hint u 4) &&
    Rect.noDiag q u && (f 0 1 && f 0 3 && f 1 2 && f 2 3)

variable {q m n u s t : ℕ} {sat : Bool} {i j x y a b w : Vertex}

theorem quality_ok {T : Table} (h : quality T x y a b w = true) :
    Stable (Word T) x y a b :=
  let ⟨r,f⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,s⟩ := Bool.and_eq_true_iff.mp r
  ⟨noSquare_ok s (corners_ok c),corners_ok c,(pop_degree _ _).symm.trans (Nat.beq_eq.mp f)⟩

theorem shade_ok (hq : layout q = true) (h : shade q i j x y = true) :
    rim (edge q) i j x = false ∧ rim (edge q) i j y = false ∧
      (hood (edge q) y).card < (hood (edge q) i).card := by
  obtain ⟨z,f⟩ := Bool.and_eq_true_iff.mp h
  have miss (k : Vertex) (hit : k=x ∨ k=y) : rim (edge q) i j k = false := by
    have e := congrArg (fun r : ℕ => r.testBit k.val) (Nat.beq_eq.mp z)
    have vis : (Nat.lor (bitAt x.val) (bitAt y.val)).testBit k.val = true := by
      rcases hit with rfl|rfl <;> simp [at_bit]
    simpa only [Nat.land_eq,Nat.testBit_and,vis,Bool.and_true,Nat.zero_testBit,wing_bit hq] using e
  exact ⟨miss _ (.inl rfl),miss _ (.inr rfl),
    by simpa only [pop_degree,parent_eq hq] using (lt_min_iff.mp (Nat.blt_eq.mp f)).1⟩

theorem flip (q : ℕ) (i j x y : Vertex) : shade q i j x y = shade q j i x y := by
  simp only [shade,wing,Nat.lor_eq,Nat.land_eq]
  rw [Nat.or_comm (bitAt i.val) (bitAt j.val),Nat.and_comm (parent q i) (parent q j),min_comm]

theorem at_pair (h : checked q m u sat = true)
    (low : s < t) (lim : t < 4)
    (e : eligible q m sat (center u) (neighbor u s) (neighbor u t) = true) :
    shade q (neighbor u s) (neighbor u t) (hint u 0) (hint u 1) = true := by
  obtain ⟨d,r⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d).2
  have edge := (Bool.and_eq_true_iff.mp e).1
  have cases : s=0 ∧ t=2 ∨ s=1 ∧ t=3 ∨ Rect.Cross s t := by unfold Rect.Cross;omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|cross
  · rw [edge] at a;contradiction
  · rw [edge] at b;contradiction
  · simp only [Bool.and_eq_true] at r
    have pick : attempt q m u sat s t = true := by
      rcases cross with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact r.1.1.1
      · exact r.1.1.2
      · exact r.1.2
      · exact r.2
    simpa only [attempt,e,Bool.not_true,Bool.false_or] using pick

theorem checked_ok (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (hsat : sat = true → 26 ≤ (marked m).card+n) (h : checked q m u sat = true)
    (first : First (marked m) n (center u) b)
    (ij : edge q i j = true) (corn : Corners (edge q) i j (center u) b)
    (best : Best (Layers.star (edge q) n i j) i (vertex n))
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) : False := by
  obtain ⟨hc,good⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1
  have source := (parent_eq hq) ▸ quality_ok good
  have inc := (Bool.and_eq_true_iff.mp hc).2
  rw [Rect.label_eq] at inc
  have find (k : Vertex) (e : edge q k (center u) = true) :
      ∃ r < 4, neighbor u r = k :=
    (labels_ok _ _ k).mp (incl inc _ ((parent_adj hq _ _).trans ((edge_sym q _ _).trans e)))
  have avoid : shade q i j (hint u 0) (hint u 1) = true := by
    obtain ⟨s,hs,rfl⟩ := find i corn.2.1
    obtain ⟨t,ht,rfl⟩ := find j corn.2.2.1
    rcases lt_trichotomy s t with l|rfl|r
    · exact at_pair h l ht (eligible_ok hq hsat first ij corn.2.2.2.1 corn.2.2.2.2)
    · exact (distinct ij rfl).elim
    · rw [flip]
      exact at_pair h r hs (eligible_ok hq hsat first ((edge_sym q _ _).trans ij)
        corn.2.2.2.2 corn.2.2.2.1)
  obtain ⟨x,y,d⟩ := shade_ok hq avoid
  exact blocks free hn ij corn source x y d cap best

end T22.Split.Sharing
#print axioms T22.Split.Sharing.checked_ok
