import T22.PriceWeak
import T22.MomentMarked

/-! For the 156 ordinary mesh tests and four reference-orbit tests,
only nine different coordinate intervals are needed. The witness for
each lower endpoint is a path, a pair of paths, or a forced contact. -/
noncomputable section
namespace T22.Price.Wide
open Finset Rank.Labels Census Moment.Interval
open scoped RealInnerProductSpace

abbrev Protect := Vertex → Vertex → Bool

def Fixed (q : ℕ) (a : Protect) (Y : Config) :=
  ∀ i j, edge q i j = true → a i j = true → 0.475 ≤ ⟪Y i,Y j⟫

def tight (q : ℕ) (i j : Vertex) (m : Route) :=
  path q i j m.i && Nat.ble (Rank.degree q m.i) 5 &&
    Nat.beq m.shape.band.n 1 && Nat.ble m.shape.band.p 809978

def high (q : ℕ) (i j : Vertex) (u : ℕ) :=
  Nat.beq u 475 ||
    (Nat.beq u 435 && Nat.ble (Rank.common q i j) 1) ||
    (Nat.beq u 115 && Nat.beq (Rank.common q i j) 0)

def guard (q w : ℕ) (a : Protect) :=
  allPairs fun i j =>
    if Nat.blt i.val j.val then
      let x := read w i j
      let d := x.shape.band
      if edge q i j then
        Nat.beq d.n 3 && Nat.beq d.u 795 &&
          (Nat.beq d.p 334978 ||
            (Nat.beq d.p 475000 && (a i j || Nat.beq (min (Rank.degree q i) (Rank.degree q j)) 4)))
      else high q i j d.u && (lowOther q w i j x || tight q i j x)
    else true

variable {Y : Config} {q w : ℕ} {a : Protect} {i j k : Vertex}

theorem small (s : State Y q) (lt : i < j) (e : path q i j k = true) (hk : Rank.degree q k ≤ 5) :
    (0.809978:ℝ) ≤ ⟪Y i,Y k⟫ + ⟪Y j,Y k⟫ :=
  let ⟨ik,jk⟩ := Bool.and_eq_true_iff.mp e
  if x : 0.475 ≤ ⟪Y i,Y k⟫ then by linarith only [x,s.edgeLo _ _ jk]
  else if y : 0.475 ≤ ⟪Y j,Y k⟫ then by linarith only [y,s.edgeLo _ _ ik]
  else
    have p : i ∈ actual Y q k := reverse.mp (inserted.mpr ⟨ik,lt_of_not_ge x⟩)
    have r : j ∈ actual Y q k := reverse.mp (inserted.mpr ⟨jk,lt_of_not_ge y⟩)
    have hc : 2 ≤ (actual Y q k).card :=
      (show 2 = ({i,j} : Finset Vertex).card by simp [lt.ne]).trans_le
        (card_le_card (insert_subset p (singleton_subset_iff.mpr r)))
    have hd := actual_size s k
    have he := s.lower k
    by omega

theorem edge_bound (s : State Y q) (f : Fixed q a Y) (h : guard q w a = true)
    (lt : i < j) (e : edge q i j = true) :
    let d := (read w i j).shape.band
    d.n = 3 ∧ (d.p:ℝ)/1000000 ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ d.hi :=
  have hp := allPairs_sound h i j
  by
    simp only [Nat.blt_eq, ← Fin.lt_def,lt,e,if_true,Bool.and_eq_true,
      Bool.or_eq_true,Nat.beq_eq] at hp
    exact ⟨hp.1.1, hp.2.elim
      (fun b => by rw [b]; norm_num; linarith only [s.edgeLo i j e])
      (fun ⟨b,x⟩ =>
        have hh := x.elim (f i j e) (s.full i j lt e)
        by rw [b]; norm_num; linarith only [hh]),
      by rw [Band.hi,hp.1.2]; norm_num; linarith only [s.cap i j lt.ne]⟩

theorem lower (s : State Y q) (f : Fixed q a Y) (h : guard q w a = true) :
    AllLower Y q w :=
  fun i j e => (lt_or_gt_of_ne (Price.different e)).elim
    (fun lt => (edge_bound s f h lt e).2.1)
    (fun gt => by rw [read_rev,real_inner_comm]; exact
      (edge_bound s f h gt ((Rank.edge_swap _ _ _).trans e)).2.1)

theorem upper (s : State Y q) (c : Compatible Y q)
    (lt : i < j) (e : edge q i j = false) {u : ℕ} (h : high q i j u = true) :
    ⟪Y i,Y j⟫ ≤ u / 1000 :=
  have hc := lost_eq s i j
  nonedge_bound s c.gaps lt e u (by
    simp only [high,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    omega)

theorem domain (s : State Y q) (c : Compatible Y q) (f : Fixed q a Y)
    (h : guard q w a = true) : Moment.Covered (span w) Y :=
  fun i j lt =>
    if e : edge q i j = true then
      let ⟨hn,hl,hu⟩ := edge_bound s f h lt e
      ⟨by simpa only [span,Entry.box,Band.lo,hn,if_true] using hl,hu⟩
    else
      have hh := allPairs_sound h i j
      by
        simp only [Nat.blt_eq, ← Fin.lt_def,lt,if_true,if_neg e,Bool.and_eq_true,
          Bool.or_eq_true] at hh
        exact ⟨hh.2.elim (lowOther_sound s c.gaps (lower s f h))
          (fun ht =>
            have hz := ht
            by
              simp only [tight,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hz
              have hp : ((read w i j).shape.band.p:ℝ) ≤ 809978 := by exact_mod_cast hz.2
              have hl := small s lt hz.1.1.1 hz.1.1.2
              have l := one_path s (i:=i) (j:=j) (k:=(read w i j).i)
                (read w i j).shape.band.p (by linarith only [hp,hl])
              simpa [span,Entry.box,Band.lo,hz.1.2] using l),
          upper s c lt (Bool.eq_false_iff.mpr e) hh.1⟩

end T22.Price.Wide
