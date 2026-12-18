import T22.FaceScore

noncomputable section
open Finset T22.DrawingCounts
open scoped RealInnerProductSpace Classical
namespace T22.Drawing.Filter.Wheel
variable {Y : Config} {T : Atlas} {k i j l m : Label} {q : ℕ}

theorem sharp (he : Eligible T q) (hc : Certified Y T q)
    (ij : T.edge i j) (im : T.edge i m) (jm : T.edge j m)
    (weak : ⟪Y i,Y m⟫ < 0.475) : 0.515 < ⟪Y i,Y j⟫ :=
  have ne : m ∉ neighbors Y i ∩ neighbors Y j := fun h =>
    weak.not_ge (mem_neighbors.mp (mem_inter.mp h).1).2
  have sub : insert m (neighbors Y i ∩ neighbors Y j) ⊆ T.nbr i ∩ T.nbr j :=
    insert_subset (mem_inter.mpr ⟨Atlas.mem_nbr.mpr im,Atlas.mem_nbr.mpr jm⟩)
      (inter_subset_inter (hc.subset i) (hc.subset j))
  have h := (card_le_card sub).trans (Atlas.common_le he.sphere.toRegular ij)
  have e : Adj Y i j := mem_neighbors.mpr ⟨(he.sphere.ne ij).symm,
    hc.independent _ _ _ im ij (he.sphere.rev jm) weak⟩
  hc.gaps.single_rim e (by unfold common;rw [card_insert_of_notMem ne] at h;omega)

theorem sharp2 (he : Eligible T q) (hc : Certified Y T q)
    (ij : T.edge i j) (im : T.edge i m) (jm : T.edge j m)
    (il : T.edge i l) (jl : T.edge j l) (ml : m ≠ l)
    (wm : ⟪Y i,Y m⟫ < 0.475) (wl : ⟪Y i,Y l⟫ < 0.475) : 0.626 < ⟪Y i,Y j⟫ :=
  have sub : ({m,l} : Finset Label) ⊆ T.nbr i ∩ T.nbr j :=
    insert_subset (mem_inter.mpr ⟨Atlas.mem_nbr.mpr im,Atlas.mem_nbr.mpr jm⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨Atlas.mem_nbr.mpr il,Atlas.mem_nbr.mpr jl⟩))
  have eq := eq_of_subset_of_card_le sub ((Atlas.common_le he.sphere.toRegular ij).trans (by simp [ml]))
  have e : Adj Y i j := mem_neighbors.mpr ⟨(he.sphere.ne ij).symm,
    hc.independent _ _ _ im ij (he.sphere.rev jm) wm⟩
  hc.gaps.double_rim e (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx =>
    have h : x ∈ ({m,l} : Finset Label) :=
      eq.symm ▸ inter_subset_inter (hc.subset i) (hc.subset j) hx
    have y := (mem_neighbors.mp (mem_inter.mp hx).1).2
    (mem_insert.mp h).elim (fun ex => wm.not_ge (ex ▸ y))
      (fun ex => wl.not_ge ((mem_singleton.mp ex) ▸ y))))

variable (s : Wheel T k)

def u (Y : Config) (i : I) := ⟪Y k,Y (s.f i)⟫
def w (Y : Config) (i : I) := decide (s.u Y i < 0.475)
def θ (Y : Config) (i : I) := Strong.corner Y (s.f (i+1)) (s.f i) k

theorem edge (i : I) : T.edge k (s.f i) :=
  have t := (s.sector (i-1)).a.edge
  by simpa only [sub_add_cancel] using t

theorem prev (i : I) : T.Tri k (s.f i) (s.f (i-1)) :=
  by simpa only [sub_add_cancel] using s.sector (i-1)

theorem weak {i : I} (e : s.w Y i = true) : ⟪Y k,Y (s.f i)⟫ < 0.475 :=
  of_decide_eq_true e

theorem slot {i : I} (e : s.w Y i = false) : 0.475 ≤ s.u Y i :=
  le_of_not_gt (of_decide_eq_false e)

theorem legal_labels (he : Eligible T q) (hc : Certified Y T q)
    (hb : Budget Y T) (hd : T.degree k = 9) : legal (s.w Y) :=
  have h (i : I) : s.w Y i = true → s.w Y (i+1) = false :=
    fun e => decide_eq_false (hc.independent k _ _ (s.edge i) (s.edge (i+1))
      (he.sphere.rev (s.sector i).b.edge) (s.weak e)).not_gt
  have eq : (univ.filter fun i => s.w Y i = true).card = (addedNbr Y T k).card :=
    card_bij (fun i _ => s.f i)
      (fun i hi => mem_sdiff.mpr ⟨Atlas.mem_nbr.mpr (s.edge i),
        fun e => (s.weak (mem_filter.mp hi).2).not_ge (mem_neighbors.mp e).2⟩)
      (fun _ _ _ _ e => s.injective e)
      fun j hj =>
        have ⟨a,e⟩ := mem_sdiff.mp hj
        have ij := Atlas.mem_nbr.mp a
        have ⟨i,hi⟩ := s.covers j ij
        have hl : ⟪Y k,Y j⟫ < 0.475 :=
          lt_of_not_ge fun ge => e (mem_neighbors.mpr ⟨(he.sphere.ne ij).symm,ge⟩)
        ⟨i,mem_filter.mpr ⟨mem_univ _, decide_eq_true (show s.u Y i < 0.475 by rw [u,hi]; exact hl)⟩,hi⟩
  have ee : (addedNbr Y T k).card + degree Y k = T.degree k :=
    card_sdiff_add_card_eq_card (hc.subset k)
  have size : (∑ i, (s.w Y i).toNat) = (addedNbr Y T k).card :=
    calc
      _ = ∑ i, if s.w Y i then 1 else (0:ℕ) :=
        sum_congr rfl fun i _ => by cases s.w Y i <;> rfl
      _ = _ := by simpa only [sum_boole,Nat.cast_id] using eq
  have hr := hb.upper k
  have seven := hb.seven k
  ⟨h,by omega⟩

end T22.Drawing.Filter.Wheel
