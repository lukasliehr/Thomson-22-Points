import T22.FaceDrawSeed
import T22.FaceDrawVolumes
import Mathlib.Data.Fintype.Sort

/-! Cyclic order of rays, cut at the reference direction. -/
noncomputable section
open T22.Drawing T22.DrawingCounts
open scoped Classical
namespace T22.FaceDraw

abbrev Ray (Y : Config) (i : L) := ↥(neighbors Y i)

namespace Seed
variable {Y : Config} (s : Seed Y) {i j k l : L}

def side (i j : L) := pos (vol apex (s.Z i) (s.Z j))
def orient (i j k : L) := pos (vol (s.Z i) (s.Z j) (s.Z k))
def prior (i j k : L) := before (s.side i j) (s.side i k) (s.orient i j k)

theorem side_swap (h : i ≠ j) : s.side j i = !(s.side i j) := by
  rw [side,side,vol_swap,pos_neg (s.pair _ _ h)]

theorem rotate (i j k : L) : s.orient i j k = s.orient j k i :=
  congrArg pos (vol_cycle _ _ _)

theorem orient_swap (hi : i ≠ j) (hk : i ≠ k) (h : j ≠ k) :
    s.orient i k j = !(s.orient i j k) := by
  rw [orient,orient,vol_swap,pos_neg (s.triple _ _ _ hi hk h)]

theorem prior_swap (hi : i ≠ j) (hk : i ≠ k) (h : j ≠ k) :
    s.prior i j k = !(s.prior i k j) := by
  rw [prior,prior,s.orient_swap hi hk h,reverse_table]

theorem prior_self (i j : L) : s.prior i j j = false := by
  have hz := vol_swap (s.Z i) (s.Z j) (s.Z j)
  simp [prior,before,orient,pos,show vol (s.Z i) (s.Z j) (s.Z j) = 0 by linarith]

theorem position (hi : i ≠ j) (hk : i ≠ k) (hl : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (s.prior i j k → s.prior i k l → s.prior i j l) ∧
    (s.orient i j l →
      ((s.prior i j k ∧ s.prior i k l) ∨ (s.prior i k l ∧ s.prior i l j) ∨
       (s.prior i l j ∧ s.prior i j k)) →
        s.orient i j k ∧ s.orient i k l) := by
  have h := turntable _ _ _ _ _ _ (mix_mid (s.pair _ _ hi)
    (s.triple _ _ _ hk hl hkl) (s.pair _ _ hk) (s.triple _ _ _ hi hl hjl)
    (s.pair _ _ hl) (s.triple _ _ _ hi hk hjk)
    (tangent_relation apex (s.Z i) (s.Z j) (s.Z k) (s.Z l)))
  simp only [prior,s.orient_swap hi hl hjl]
  exact h

def earlier (i : L) (a b : Ray Y i) : Prop := s.prior i a b

theorem flip {a b : Ray Y i} (e : a ≠ b) :
    s.earlier i a b ↔ ¬s.earlier i b a := by
  have h := s.prior_swap (adj_ne a.property) (adj_ne b.property) (fun h => e (Subtype.ext h))
  simp [earlier,h]

theorem order (i : L) : IsStrictTotalOrder (Ray Y i) (s.earlier i) := by
  refine { trichotomous := ?_, irrefl := ?_, trans := ?_ }
  · exact fun a b e f => Classical.byContradiction fun h => e ((s.flip h).mpr f)
  · exact fun a => by simp [earlier,s.prior_self]
  · intro a b c hab hbc
    exact
      have ne {d e : Ray Y i} (h : s.earlier i d e) : d.val ≠ e.val :=
        fun eq => (by simp [earlier,eq,s.prior_self] at h)
      have hc : a.val ≠ c.val := fun eq =>
        (s.flip (a := a) (b := b) (fun h => ne hab (congrArg Subtype.val h))).mp hab
          (by rw [Subtype.ext eq]; exact hbc)
      (s.position (adj_ne a.property) (adj_ne b.property)
        (adj_ne c.property) (ne hab) hc (ne hbc)).1 hab hbc

theorem mk_index (α : Type) [Fintype α] (r : α → α → Prop) [IsStrictTotalOrder α r] :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ a b, e a < e b ↔ r a b := by
  let _ := linearOrderOfSTO r
  exact ⟨(Fintype.orderIsoFinOfCardEq α rfl).toEquiv.symm,
    fun _ _ => (Fintype.orderIsoFinOfCardEq α rfl).symm.lt_iff_lt⟩

theorem rank_exists (i : L) : ∃ e : Ray Y i ≃ Fin (Fintype.card (Ray Y i)),
    ∀ a b, e a < e b ↔ s.earlier i a b :=
  letI := s.order i
  mk_index _ (s.earlier i)

def index (i : L) : Ray Y i ≃ Fin (Fintype.card (Ray Y i)) := (s.rank_exists i).choose

theorem index_lt {a b : Ray Y i} :
    s.index i a < s.index i b ↔ s.prior i a b := (s.rank_exists i).choose_spec a b

end Seed
end T22.FaceDraw
