import T22.RefBands

/-! Four product and chord intervals and an explicit common-neighbor
witness for each nonedge where the lower endpoint improves on −1. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Reference
open Face

inductive Band where
  | contact
  | sparse
  | single (k : Label)
  | double (k l : Label)

def Band.valid (i j : Label) : Band → Bool
  | .contact => edge i j
  | .sparse => decide (edge i j = false ∧ ¬ ∃ k, edge i k = true ∧ edge j k = true)
  | .single k => decide (edge i j = false ∧ edge i k = true ∧ edge j k = true)
  | .double k l => decide (edge i j = false ∧ k ≠ l ∧ edge i k = true ∧ edge j k = true ∧
                           edge i l = true ∧ edge j l = true)

def bands : Label → Label → Band :=
  ![![.sparse, .sparse, .contact, .sparse, .sparse, .contact, .double 13 19, .double 5 15, .sparse, .double 15 19, .double 2 12, .double 2 5, .contact, .contact, .sparse, .contact, .sparse, .double 12 13, .single 5, .contact, .sparse, .single 13],
    ![.sparse, .sparse, .sparse, .contact, .single 3, .sparse, .double 14 21, .sparse, .double 3 14, .sparse, .double 17 20, .single 20, .single 17, .double 17 21, .contact, .sparse, .double 3 20, .contact, .sparse, .sparse, .contact, .contact],
    ![.contact, .sparse, .sparse, .sparse, .sparse, .contact, .sparse, .single 5, .sparse, .sparse, .contact, .contact, .contact, .double 0 12, .sparse, .double 0 5, .single 11, .double 10 12, .double 5 11, .single 0, .double 10 11, .sparse],
    ![.sparse, .contact, .sparse, .sparse, .contact, .sparse, .double 8 14, .double 4 8, .contact, .single 8, .single 20, .double 16 20, .sparse, .sparse, .contact, .sparse, .contact, .double 1 20, .double 4 16, .sparse, .contact, .double 1 14],
    ![.sparse, .single 3, .sparse, .contact, .sparse, .double 7 18, .single 8, .contact, .contact, .double 7 8, .sparse, .double 16 18, .sparse, .sparse, .double 3 8, .single 7, .contact, .sparse, .contact, .sparse, .double 3 16, .sparse],
    ![.contact, .sparse, .contact, .sparse, .double 7 18, .sparse, .sparse, .contact, .single 7, .double 7 15, .double 2 11, .contact, .double 0 2, .single 0, .sparse, .contact, .double 11 18, .sparse, .contact, .double 0 15, .single 11, .sparse],
    ![.double 13 19, .double 14 21, .sparse, .double 8 14, .single 8, .sparse, .sparse, .double 8 9, .contact, .contact, .sparse, .sparse, .single 13, .contact, .contact, .double 9 19, .sparse, .double 13 21, .sparse, .contact, .sparse, .contact],
    ![.double 5 15, .sparse, .single 5, .double 4 8, .contact, .contact, .double 8 9, .sparse, .contact, .contact, .sparse, .double 5 18, .sparse, .sparse, .single 8, .contact, .double 4 18, .sparse, .contact, .double 9 15, .sparse, .sparse],
    ![.sparse, .double 3 14, .sparse, .contact, .contact, .single 7, .contact, .contact, .sparse, .contact, .sparse, .sparse, .sparse, .single 6, .contact, .double 7 9, .double 3 4, .sparse, .double 4 7, .double 6 9, .single 3, .double 6 14],
    ![.double 15 19, .sparse, .sparse, .single 8, .double 7 8, .double 7 15, .contact, .contact, .contact, .sparse, .sparse, .sparse, .sparse, .double 6 19, .double 6 8, .contact, .sparse, .sparse, .single 7, .contact, .sparse, .single 6],
    ![.double 2 12, .double 17 20, .contact, .single 20, .sparse, .double 2 11, .sparse, .sparse, .sparse, .sparse, .sparse, .contact, .contact, .double 12 17, .sparse, .sparse, .double 11 20, .contact, .single 11, .sparse, .contact, .single 17],
    ![.double 2 5, .single 20, .contact, .double 16 20, .double 16 18, .contact, .sparse, .double 5 18, .sparse, .sparse, .contact, .sparse, .double 2 10, .sparse, .sparse, .single 5, .contact, .double 10 20, .contact, .sparse, .contact, .sparse],
    ![.contact, .single 17, .contact, .sparse, .sparse, .double 0 2, .single 13, .sparse, .sparse, .sparse, .contact, .double 2 10, .sparse, .contact, .sparse, .single 0, .sparse, .contact, .sparse, .double 0 13, .double 10 17, .double 13 17],
    ![.contact, .double 17 21, .double 0 12, .sparse, .sparse, .single 0, .contact, .sparse, .single 6, .double 6 19, .double 12 17, .sparse, .contact, .sparse, .double 6 21, .double 0 19, .sparse, .contact, .sparse, .contact, .single 17, .contact],
    ![.sparse, .contact, .sparse, .contact, .double 3 8, .sparse, .contact, .single 8, .contact, .double 6 8, .sparse, .sparse, .sparse, .double 6 21, .sparse, .sparse, .single 3, .double 1 21, .sparse, .single 6, .double 1 3, .contact],
    ![.contact, .sparse, .double 0 5, .sparse, .single 7, .contact, .double 9 19, .contact, .double 7 9, .contact, .sparse, .single 5, .single 0, .double 0 19, .sparse, .sparse, .sparse, .sparse, .double 5 7, .contact, .sparse, .sparse],
    ![.sparse, .double 3 20, .single 11, .contact, .contact, .double 11 18, .sparse, .double 4 18, .double 3 4, .sparse, .double 11 20, .contact, .sparse, .sparse, .single 3, .sparse, .sparse, .single 20, .contact, .sparse, .contact, .sparse],
    ![.double 12 13, .contact, .double 10 12, .double 1 20, .sparse, .sparse, .double 13 21, .sparse, .sparse, .sparse, .contact, .double 10 20, .contact, .contact, .double 1 21, .sparse, .single 20, .sparse, .sparse, .single 13, .contact, .contact],
    ![.single 5, .sparse, .double 5 11, .double 4 16, .contact, .contact, .sparse, .contact, .double 4 7, .single 7, .single 11, .contact, .sparse, .sparse, .sparse, .double 5 7, .contact, .sparse, .sparse, .sparse, .double 11 16, .sparse],
    ![.contact, .sparse, .single 0, .sparse, .sparse, .double 0 15, .contact, .double 9 15, .double 6 9, .contact, .sparse, .sparse, .double 0 13, .contact, .single 6, .contact, .sparse, .single 13, .sparse, .sparse, .sparse, .double 6 13],
    ![.sparse, .contact, .double 10 11, .contact, .double 3 16, .single 11, .sparse, .sparse, .single 3, .sparse, .contact, .contact, .double 10 17, .single 17, .double 1 3, .sparse, .contact, .contact, .double 11 16, .sparse, .sparse, .double 1 17],
    ![.single 13, .contact, .sparse, .double 1 14, .sparse, .sparse, .contact, .sparse, .double 6 14, .single 6, .single 17, .sparse, .double 13 17, .contact, .contact, .sparse, .sparse, .contact, .sparse, .double 6 13, .double 1 17, .sparse]]

set_option maxHeartbeats 12000000 in
theorem band_valid : ∀ i j, i < j → Band.valid i j (bands i j) = true := by decide +kernel

structure Segments where
  prod : Labelled.Span
  dist : Labelled.Chord prod

def sparseSeg : Segments where
  prod := ⟨-1,23/200,by norm_num⟩
  dist := ⟨⟨1533862299080103570/2^60,2305843009213693952/2^60,by norm_num⟩,
    by norm_num,by norm_num,by norm_num⟩

def contactSeg : Segments where
  prod := ⟨19/40,159/200,by norm_num⟩
  dist := ⟨⟨738229963000564958/2^60,1181392989472242326/2^60,by norm_num⟩,
    by norm_num,by norm_num,by norm_num⟩

def doubleSeg : Segments where
  prod := ⟨-49721449/100000000,19/40,by norm_num⟩
  dist := ⟨⟨1181392989472242325/2^60,1995063615929494600/2^60,by norm_num⟩,
    by norm_num,by norm_num,by norm_num⟩

def singleSeg : Segments where
  prod := ⟨-439/800,19/40,by norm_num⟩
  dist := ⟨⟨1181392989472242325/2^60,2029109094391865594/2^60,by norm_num⟩,
    by norm_num,by norm_num,by norm_num⟩

def Band.segment : Band → Segments
  | .contact => contactSeg
  | .sparse => sparseSeg
  | .single _ => singleSeg
  | .double _ _ => doubleSeg

theorem band_bounds {Y : Config} (ha : admissible Y) (hd : Domain Y) {i j : Label}
    (hij : i < j) (b : Band) (ok : Band.valid i j b = true) :
    ⟪Y i,Y j⟫ ∈ Set.Icc b.segment.prod.lo b.segment.prod.hi :=
  match b with
  | .contact => show ⟪Y i,Y j⟫ ∈ Set.Icc (19/40) (159/200) from
      have e := (hd i j hij).1 ok
      ⟨by linarith only [e.1],by linarith only [e.2]⟩
  | .sparse => show ⟪Y i,Y j⟫ ∈ Set.Icc (-1) (23/200) from
      have h : edge i j = false ∧ ¬ ∃ k, edge i k = true ∧ edge j k = true :=
        of_decide_eq_true ok
      have hl : |⟪Y i,Y j⟫| ≤ 1 := by simpa [ha.2] using abs_real_inner_le_norm (Y i) (Y j)
      ⟨(abs_le.mp hl).1,by linarith only [(hd i j hij).2.2 h.2 h.1]⟩
  | .single k => show ⟪Y i,Y j⟫ ∈ Set.Icc (-439/800) (19/40) from
      have h : edge i j = false ∧ edge i k = true ∧ edge j k = true := of_decide_eq_true ok
      ⟨shared_one ha hd h.2.1 h.2.2,by linarith only [(hd i j hij).2.1 h.1]⟩
  | .double k l => show ⟪Y i,Y j⟫ ∈ Set.Icc (-49721449/100000000) (19/40) from
      have h : edge i j = false ∧ k ≠ l ∧ edge i k = true ∧ edge j k = true ∧
          edge i l = true ∧ edge j l = true := of_decide_eq_true ok
      ⟨shared_two ha hd h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2,
       by linarith only [(hd i j hij).2.1 h.1]⟩

def segment (i j : Label) : Segments := (bands (min i j) (max i j)).segment

theorem in_box {Y : Config} (ha : admissible Y) (hd : Domain Y) :
    Labelled.InBox (fun i j => (segment i j).prod) Y :=
  fun i j hij =>
    (lt_or_gt_of_ne hij).elim
      (fun h => by simpa only [segment,min_eq_left h.le,max_eq_right h.le] using
        band_bounds ha hd h _ (band_valid i j h))
      (fun h => by simpa only [segment,min_eq_right h.le,max_eq_left h.le,real_inner_comm (Y j) (Y i)] using
        band_bounds ha hd h _ (band_valid j i h))

end T22.Reference
