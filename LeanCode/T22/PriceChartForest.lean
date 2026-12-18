import T22.PriceChartPanels

/-! A reusable triangle test for all leaves of the three insertion
forests. Labels pass directly to the original price record. Product
cuts are in the standard eighths of the contact interval. -/
noncomputable section
namespace T22.Price.Chart.Forest
open CAP CAP.Enum Rank.Labels Strong
open Rank (Label)
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def rangeOK (L : Limits) (i j : Label) :=
  Nat.blt (L.begin i j) 8 && Nat.blt (L.begin i j) (L.stop i j)

def mode (q : ℕ) (L : Limits) (d : Detail) (i j k : Label) (w : Bool) :=
  !free L j k w || !free L k i false || !free L i j false ||
    price w (slice L j k w false) (slice L k i false w) (slice L i j false w)
      (d.weight q i j k w)

def pair (q : ℕ) (L : Limits) (d : Detail) (j k : Label) :=
  if edge q j k then
    rangeOK L j k && (!Nat.blt j.val k.val || allV fun i =>
      !(face q i j k) ||
      ((!Nat.blt i.val j.val || mode q L d i j k false) &&
       (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
         mode q L d i j k true)))
  else true

def accepts (q : ℕ) (L : Limits) (d : Detail) :=
  Nat.blt q (Nat.shiftLeft 1 234) && allPairs (pair q L d)

variable {L : Limits} {D : Cell} {q : ℕ} {d : Detail} {i j k : Label} {w r : Bool} {t : ℝ}

theorem limits (h : accepts q L d = true) (he : edge q i j = true) :
    L.begin i j < 8 ∧ L.begin i j < L.stop i j :=
  have v := allPairs_sound (Bool.and_eq_true_iff.mp h).2 i j
  by rw [pair,if_pos he] at v
     simpa only [rangeOK,Bool.and_eq_true,Nat.blt_eq] using (Bool.and_eq_true_iff.mp v).1

theorem interval (h : accepts q L d = true) (he : edge q i j = true)
    (ht : live L i j w r t) :
    ∃ n, n < Fit.count w r ∧ (slice L i j w r).has n ∧
      ∃ u ∈ Set.Icc (0:ℝ) 1, t = Fit.coord w r n u :=
  let ⟨a,b⟩ := limits h he
  let ⟨n,hl,hh,z⟩ := Grid.selected a b ht.2.1 ht.2.2
  ⟨n,hh.trans_le (Grid.ends w r a b).2,⟨hl,hh⟩,z⟩

theorem one (h : accepts q L d = true) (hf : face q i j k = true)
    (e : mode q L d i j k w = true) : Shape L d.plan q i j k w :=
  fun x y z hx hy hz =>
    let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
      from by simpa only [face,Bool.and_eq_true] using hf
    let ⟨u,hu,ha,l,hl,hx'⟩ := interval h jk hx
    let ⟨v,hv,hb,m,hm,hy'⟩ := interval h ((Rank.edge_swap q k i).trans ik) hy
    let ⟨t,ht,hc,n,hn,hz'⟩ := interval h ij hz
    have ok : price w (slice L j k w false) (slice L k i false w) (slice L i j false w)
        (d.weight q i j k w) = true :=
      by simpa only [mode,hx.1,hy.1,hz.1,Bool.not_true,Bool.false_or] using e
    have cost := (panel_ok ok hu hv ht ha hb hc l m n hl hm hn).trans
      (Tri.weighted Fit.accurate _ hu hv ht hl hm hn)
    by
      rw [← hx',← hy',← hz',d.weight_eq hf] at cost
      exact nonneg_of_mul_nonneg_right cost (by norm_num)

theorem sorted (h : accepts q L d = true) : Sorted L d.plan q :=
  let ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  have hq := (Nat.blt_eq.mp u).trans_eq (Nat.one_shiftLeft _)
  fun i j k lt hf a he hx =>
    have e := (Bool.and_eq_true_iff.mp hf).2
    have f := allPairs_sound v j k
    by
      rw [pair,if_pos e] at f
      have g := ((Bool.or_eq_true _ _).mp (Bool.and_eq_true_iff.mp f).2).resolve_left
        (fun t => Bool.false_ne_true (((Bool.not_eq_true' _).mp t).symm.trans (Nat.blt_eq.mpr lt)))
      have t := allV_sound g i
      simp only [hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
        Speed.degree_eq hq,Nat.beq_eq] at t
      cases a
      · exact one h hf (t.1.resolve_left (fun x => Bool.false_ne_true (x.symm.trans
          (Nat.blt_eq.mpr (hx rfl)))))
      · exact one h hf (t.2.resolve_left (fun x => x.elim (he rfl).1 (he rfl).2))

theorem triangle (h : L.covers q D) (hs : L.symmetric) (e : accepts q L d = true) :
    Triangles D q d.plan :=
  (sorted e).triangles h hs

end T22.Price.Chart.Forest
#print axioms T22.Price.Chart.Forest.triangle
