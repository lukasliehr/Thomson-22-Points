import T22.FaceAzimuth

/-!
# Improved valence filter

A completed vertex of degree ten would have five original neighbors and
five inserted ones. Every consecutive pair would alternate between these
types. All five original neighbors would therefore lie strictly above
product 0.626 with the pole while missing each other at 0.475.
-/
noncomputable section
open scoped RealInnerProductSpace Classical
open Finset T22.DrawingCounts Real
namespace T22.Drawing
variable {Y : Config} {T : Atlas} {q : ℕ} {i j k : Label}

def addedNbr (Y : Config) (T : Atlas) (i : Label) := T.nbr i \ neighbors Y i

namespace Certified
variable (hc : Certified Y T q)
include hc

theorem subset (i : Label) : neighbors Y i ⊆ T.nbr i :=
  fun _ e => Atlas.mem_nbr.mpr (hc.complete _ _ (mem_neighbors.mp e).1.symm (mem_neighbors.mp e).2)

theorem noflag (he : Eligible T q) (e : j ∈ addedNbr Y T i)
    (a : T.edge i k) (b : T.edge j k) : k ∈ neighbors Y i :=
  have ij := Atlas.mem_nbr.mp (mem_sdiff.mp e).1
  have lo : ⟪Y i,Y j⟫ < 0.475 := lt_of_not_ge fun lt =>
    (mem_sdiff.mp e).2 (mem_neighbors.mpr ⟨(he.sphere.ne ij).symm,lt⟩)
  mem_neighbors.mpr ⟨(he.sphere.ne a).symm,hc.independent _ _ _ ij a b lo⟩

theorem succ_contact (he : Eligible T q) (e : j ∈ addedNbr Y T i) :
    T.turn j i ∈ neighbors Y i :=
  have ij := Atlas.mem_nbr.mp (mem_sdiff.mp e).1
  have ⟨_,t⟩ := he.tri _ _ (he.sphere.rev ij)
  t.a.next.symm ▸ hc.noflag he e t.b.edge (he.sphere.rev t.c.edge)

theorem prev_added (he : Eligible T q) (sat : T.degree i = 2 * degree Y i)
    (e : k ∈ neighbors Y i) : ∃ j ∈ addedNbr Y T i, T.turn j i = k :=
  let follow := fun j => T.turn j i
  have sub : (addedNbr Y T i).image follow ⊆ neighbors Y i :=
    image_subset_iff.mpr fun _ h => hc.succ_contact he h
  have inj : Set.InjOn follow (addedNbr Y T i) :=
    fun _ hx _ hy h => he.sphere.inj (he.sphere.rev (Atlas.mem_nbr.mp (mem_sdiff.mp hx).1))
      (he.sphere.rev (Atlas.mem_nbr.mp (mem_sdiff.mp hy).1)) h
  have a : (addedNbr Y T i).card + degree Y i = T.degree i :=
    card_sdiff_add_card_eq_card (hc.subset i)
  have eq := eq_of_subset_of_card_le sub
    (show degree Y i ≤ ((addedNbr Y T i).image follow).card from
      (show degree Y i ≤ (addedNbr Y T i).card by omega).trans (card_image_of_injOn inj).ge)
  mem_image.mp (eq.symm ▸ e)

theorem no_pair (he : Eligible T q) (sat : T.degree i = 2 * degree Y i)
    (e : j ∈ neighbors Y i) (f : k ∈ neighbors Y i) : ¬T.edge j k :=
  have avoid (x y) (x' : x ∈ neighbors Y i) (y' : y ∈ neighbors Y i)
      (p : T.turn x i = y) : False :=
    have ⟨_,hz,h⟩ := hc.prev_added he sat y'
    have zt := Atlas.mem_nbr.mp (mem_sdiff.mp hz).1
    have xt := Atlas.mem_nbr.mp (hc.subset i x')
    have eq := he.sphere.inj (he.sphere.rev zt) (he.sphere.rev xt) (h.trans p.symm)
    (mem_sdiff.mp hz).2 (eq.symm ▸ x')
  fun edge =>
    have ij := Atlas.mem_nbr.mp (hc.subset i e)
    have ik := Atlas.mem_nbr.mp (hc.subset i f)
    (he.sphere.clique j i k (he.sphere.rev ij) ik (he.sphere.rev edge)).elim
      (fun t => avoid j k e f t.a.next) (fun t => avoid k j f e t.a.next)

theorem isolated (he : Eligible T q) (sat : T.degree i = 2 * degree Y i)
    (e : j ∈ neighbors Y i) : 0.626 < ⟪Y i,Y j⟫ :=
  hc.gaps.double_rim e (card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ hk =>
    hc.no_pair he sat e (mem_inter.mp hk).1 (Atlas.mem_nbr.mp (hc.subset j (mem_inter.mp hk).2))))

end Certified
end T22.Drawing
