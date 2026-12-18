import T22.LocalStrongSound
import T22.LocalStrongArc

/-! For each neighbor there is one entering and one leaving triangle.
Summing the azimuth differences telescopes, with one wrap at the minimum. -/
namespace T22.Strong.Polar
open Real Finset FaceDraw Drawing Rank.Labels
open Rank (edge_swap)
open scoped RealInnerProductSpace Classical
noncomputable section

variable {Y : Config} {q : ℕ} {k i j : Label}

def direct (q : ℕ) (Y : Config) (k i j : Label) :=
  face q k i j = true ∧ 0 < vol (Y k) (Y i) (Y j)

theorem near (hf : Census.Full Y q) (e : edge q k i = true) : Weak.Near Y k i :=
  ⟨Price.different e,le_trans (by norm_num) (hf _ _ e)⟩

theorem opposite (hs : Census.State Y q) (hf : Census.Full Y q) (nc : NoCross Y 0.470)
    (i k : Label) {a b : Label} (ha : face q k i a = true) (hb : face q k i b = true)
    (ne : a ≠ b) :
    vol (Y k) (Y i) (Y a) * vol (Y k) (Y i) (Y b) < 0 :=
  let ⟨⟨hki,hka⟩,hia⟩ := show (edge q k i = true ∧ edge q k a = true) ∧ edge q i a = true
    from by simpa only [face,Bool.and_eq_true] using ha
  let ⟨⟨_,hkb⟩,hib⟩ := show (edge q k i = true ∧ edge q k b = true) ∧ edge q i b = true
    from by simpa only [face,Bool.and_eq_true] using hb
  by
    rw [← vol_cycle (Y a),← vol_cycle (Y b)]
    exact Weak.opposite hs nc (near hf hki) (near hf hka) (near hf hia)
      (near hf hkb) (near hf hib) ne

theorem face_flip (q : ℕ) (k i j : Label) : face q k j i = face q k i j := by
  simp only [face,edge_swap q j i,Bool.and_comm (edge q k i) (edge q k j)]

theorem both (hs : Census.State Y q) (hf : Census.Full Y q) (nc : NoCross Y 0.470)
    (k i : Label) (w : ℝ) :
    (∑ j, if direct q Y k i j then w else 0) = (if edge q k i then w else 0) ∧
    (∑ j, if direct q Y k j i then w else 0) = (if edge q k i then w else 0) :=
  if h : edge q k i = true then
    let ⟨a,b,ne,hab⟩ := card_eq_two.mp (common_faces hs.toValidCounts k i h)
    have ha : face q k i a = true := (mem_filter.mp (hab.symm ▸
      (show a ∈ ({a,b}:Finset Label) by simp) : a ∈ univ.filter (fun j => face q k i j = true))).2
    have hb : face q k i b = true := (mem_filter.mp (hab.symm ▸
      (show b ∈ ({a,b}:Finset Label) by simp) : b ∈ univ.filter (fun j => face q k i j = true))).2
    have he (p : Label → Prop) :
        (∑ j, if face q k i j = true ∧ p j then w else 0) =
          (if p a then w else 0) + (if p b then w else 0) := by
      simp only [ite_and]
      rw [← sum_filter,hab,sum_pair ne]
    have ho := opposite hs hf nc i k ha hb ne
    by
      simp only [direct,face_flip q k i,vol_swap (Y k) (Y i),h,if_true]
      rw [he (fun j => 0 < -vol (Y k) (Y j) (Y i)),he (fun j => 0 < vol (Y k) (Y j) (Y i))]
      rw [vol_swap (Y k) (Y i) (Y a),vol_swap (Y k) (Y i) (Y b)] at ho
      rcases mul_neg_iff.mp ho with hab|hba <;>
        simp <;>
        split_ifs <;> simp_all <;> linarith
  else by simp [direct,face,h]

theorem double_arc (hs : Census.State Y q) (hf : Census.Full Y q)
    (g : Gaps Y) (k i j : Label) :
    (if face q i j k then Strong.corner Y i j k else 0) =
      (if direct q Y k i j then Strong.corner Y i j k else 0) +
      (if direct q Y k j i then Strong.corner Y j i k else 0) :=
  have he : Strong.corner Y j i k = Strong.corner Y i j k := by
    simp only [Strong.corner,angle,real_inner_comm (Y i) (Y j),mul_comm]
  if h : face q k i j = true then
    have hm := Bool.and_eq_true_iff.mp h
    have hv := Bool.and_eq_true_iff.mp hm.1
    have ho := tri_vol hs.minimal.1 g (contact hf hv.1) (contact hf hv.2) (contact hf hm.2)
    (lt_or_gt_of_ne ho).elim
      (fun e => by simp [direct,face_flip q k i,← cyclic_face q k i j,h,
        vol_swap (Y k) (Y j) (Y i),e,he,e.not_gt])
      (fun e => by simp [direct,face_flip q k i,← cyclic_face q k i j,h,
        vol_swap (Y k) (Y j) (Y i),e,e.not_gt])
  else by simp [direct,face_flip q k i,← cyclic_face q k i j,h]

end
end T22.Strong.Polar
