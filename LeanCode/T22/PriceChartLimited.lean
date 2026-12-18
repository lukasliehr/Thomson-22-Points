import T22.PriceChartGrid
import T22.PriceChartSorted
import T22.ParamForest

/-! Retain every product interval and marking condition while ordering
the three labels. No independent positioning of the shape constraints
is required after passing to the sorted triple. -/
noncomputable section
namespace T22.Price.Chart.Forest
open Rank.Labels Strong
open Rank (Label)
open Rank.Star (Marking)
set_option maxHeartbeats 1200000

def free (L : Limits) (i j : Label) (a : Bool) :=
  if a then L.allowed i j else !(L.required i j)

def live (L : Limits) (i j : Label) (a r : Bool) (t : ℝ) :=
  free L i j a = true ∧ t ∈ box a r ∧ Grid.clip t (L.begin i j) (L.stop i j)

def Shape (L : Limits) (p : Plan) (q : ℕ) (i j k : Label) (w : Bool) :=
  ∀ x y z, live L j k w false x → live L k i false w y → live L i j false w z →
    0 ≤ three p q i j k w false false x y z

def Sorted (L : Limits) (p : Plan) (q : ℕ) :=
  ∀ i j k, j < k → face q i j k = true → ∀ w, eligible q j k w → (w = false → i < j) →
    Shape L p q i j k w

def Angles (L : Limits) (p : Plan) (q : ℕ) :=
  ∀ i j k, face q i j k = true → ∀ w, eligible q j k w → Shape L p q i j k w

variable {q : ℕ} {p : Plan} {L : Limits} {i j k : Label} {a r w : Bool}
  {D : Cell} {W : Marking} {x y z : ℝ}

theorem live.flip (h : live L i j a r x) (s : L.symmetric) : live L j i a r x :=
  by simpa only [live,free,s.1 i j,s.2.1 i j,s.2.2.1 i j,s.2.2.2 i j] using h

theorem flip (s : L.symmetric) (h : Shape L p q i k j w) : Shape L p q i j k w :=
  fun x y z hx hy hz => by
    rw [← three_rev]
    exact h x z y (hx.flip s) (hz.flip s) (hy.flip s)

theorem move (h : Shape L p q j k i false) : Shape L p q i j k false :=
  fun x y z hx hy hz => by rw [rotate]; exact h y z x hy hz hx

theorem Sorted.plain (s : L.symmetric) (h : Sorted L p q)
    (hf : face q i j k = true) : Shape L p q i j k false :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using hf
  have r := (cyclic_face q i j k).symm.trans hf
  have u := (cyclic_face q j k i).symm.trans r
  have ok {a b c : Label} (lt : a < b) (gt : b < c) (e : face q a b c = true) :
      Shape L p q a b c false := h a b c gt e false (fun f => Bool.false_ne_true f |>.elim) (fun _ => lt)
  (lt_or_gt_of_ne (different ij)).elim
    (fun l => (lt_or_gt_of_ne (different jk)).elim
      (fun m => ok l m hf)
      (fun m => (lt_or_gt_of_ne (different ik)).elim
        (fun n => flip s (ok n m (flip_face hf)))
        (fun n => move (move (ok n l u)))))
    (fun l => (lt_or_gt_of_ne (different ik)).elim
      (fun m => move (flip s (ok l m (flip_face r))))
      (fun m => (lt_or_gt_of_ne (different jk)).elim
        (fun n => move (ok n m r))
        (fun n => move (move (flip s (ok n l (flip_face u)))))))

theorem Sorted.all (s : L.symmetric) (h : Sorted L p q) : Angles L p q :=
  fun _ _ _ hf w he =>
    if e : w = false then e.symm ▸ h.plain s hf
    else
      have ne := different (Bool.and_eq_true_iff.mp hf).2
      (lt_or_gt_of_ne ne).elim
        (fun l => h _ _ _ l hf w he (fun x => (e x).elim))
        (fun l => flip s (h _ _ _ l (flip_face hf) w (fun x => (he x).symm) (fun x => (e x).elim)))

theorem four (h : Angles L p q) (hf : face q i j k = true)
    (a b c : Bool) (e : Pattern q i j k c b a)
    (hx : live L j k a (c || b) x) (hy : live L k i b (c || a) y)
    (hz : live L i j c (b || a) z) : 0 ≤ three p q i j k a b c x y z :=
  have r := (cyclic_face q i j k).symm.trans hf
  have u := (cyclic_face q j k i).symm.trans r
  have n := e.one
  by
    cases a <;> cases b <;> cases c <;> try contradiction
    · exact h _ _ _ hf false e.third x y z hx hy hz
    · rw [rotate,rotate]; exact h _ _ _ u true e.first z x y hz hx hy
    · rw [rotate]; exact h _ _ _ r true (fun v => (e.second v).symm) y z x hy hz hx
    · exact h _ _ _ hf true e.third x y z hx hy hz

theorem current (h : L.covers q D) (hw : D.PossibleIn q W)
    (hf : face q i j k = true) (hd : x ∈ D.band i j) (ht : fits q W i j x) :
    live L i j (mark W i j) (mark W i k || mark W j k) x :=
  have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  have hp := h W hw
  ⟨by
    unfold free
    split
    next he => exact hp.2.1 i j he
    next he => simp [Bool.eq_false_of_not_eq_true (mt (hp.1 i j) he)],
    hw.1.cell hf ht,by
      simpa only [Limits.inside,Grid.clip,limit,e,if_true] using hp.2.2 i j (different e) x hd ht⟩

def Triangles (D : Cell) (q : ℕ) (p : Plan) :=
  ∀ W, D.PossibleIn q W → ∀ i j k, face q i j k = true →
    ∀ t ∈ D.band i j, ∀ u ∈ D.band i k, ∀ v ∈ D.band j k,
    fits q W i j t → fits q W i k u → fits q W j k v →
    0 ≤ localFee p q W i j k t u v + localFee p q W j k i v t u + localFee p q W k i j u v t

theorem Sorted.triangles (h : L.covers q D) (hs : L.symmetric) (e : Sorted L p q) :
    Triangles D q p :=
  fun W hw i j k hf z dz y dy x dx hz hy hx =>
    have r := (cyclic_face q i j k).symm.trans hf
    have ht := current h hw hf dz hz
    have hu := current h hw r dx hx
    have hv := current h hw ((cyclic_face _ _ _ _).trans (reverse_face r)) dy hy
    by
      rw [← three_eq hw.1 hf]
      rw [mark_rev hw.1 j i,mark_rev hw.1 k i] at hu
      rw [mark_rev hw.1 k j] at hv
      exact four (e.all hs) hf _ _ _ (hw.1.pattern hf) hu (hv.flip hs) ht

end T22.Price.Chart.Forest
