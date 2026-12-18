import T22.FaceDrawFace
import T22.FaceDrawPred

noncomputable section
open T22.Drawing
namespace T22.FaceDraw.Seed
variable {Y : Config} (s : Seed Y) {i j k : L}

def predecessor (i : L) : Equiv.Perm (Ray Y i) :=
  (s.index i).trans ((predPerm _).trans (s.index i).symm)

theorem index_pred (a : Ray Y i) : s.index i (s.predecessor i a) = prv (s.index i a) := by
  simp [predecessor,predPerm]

theorem iterate_pred (a b : Ray Y i) : ∃ n : ℕ, (⇑(s.predecessor i))^[n] a = b := by
  obtain ⟨n,hn⟩ := meet_all (s.index i a) (s.index i b)
  exact
    have h : Function.Semiconj (s.index i) (⇑(s.predecessor i)) prv := fun a => s.index_pred a
    ⟨n,(s.index i).injective (((h.iterate_right n) a).trans hn)⟩

def follow (i j : L) (h : Adj Y i j) : L := s.predecessor i ⟨j,h⟩

theorem follow_adj (h : Adj Y i j) : Adj Y i (s.follow i j h) :=
  (s.predecessor i ⟨j,h⟩).property

theorem inside {a b : Ray Y i} (ha : a ≠ b)
    (hne : s.predecessor i b ≠ a) (h₁ : s.orient i a b) :
    s.orient i a (s.predecessor i b) ∧ s.orient i (s.predecessor i b) b := by
  have he := between (s.index i a) (s.index i b) ((s.index i).injective.ne ha)
    (by rw [← s.index_pred]; exact (s.index i).injective.ne hne)
  simp only [← s.index_pred,s.index_lt] at he
  exact
    have hnb : (s.predecessor i b).val ≠ b.val :=
      fun hab => by
        simp only [hab,s.prior_self,Bool.false_eq_true,false_and,and_false,false_or] at he
        exact (s.flip ha.symm).mp he.1 he.2
    (s.position (adj_ne a.property) (adj_ne (s.predecessor i b).property)
      (adj_ne b.property) (fun e => hne (Subtype.ext e.symm))
      (fun e => ha (Subtype.ext e)) hnb).2 h₁ he


theorem consecutive (hij : Adj Y i j) (hik : Adj Y i k) (hjk : Adj Y j k)
    (h₁ : s.orient i j k) : s.follow i k hik = j := by
  by_contra h₀
  exact
    have hne : s.predecessor i ⟨k,hik⟩ ≠ (⟨j,hij⟩ : Ray Y i) :=
      fun e => h₀ (congrArg Subtype.val e)
    have hab := s.inside (a := ⟨j,hij⟩) (b := ⟨k,hik⟩)
      (fun e => adj_ne hjk (congrArg Subtype.val e)) hne h₁
    have hnk : k ≠ s.follow i k hik :=
      fun e => by
        have hb : s.orient i (s.follow i k hik) k := hab.2
        have hc := vol_swap (s.Z i) (s.Z k) (s.Z k)
        rw [←e,orient_pos] at hb
        linarith
    s.gap_excludes hij hik hjk (s.follow_adj hik) (Ne.symm h₀) hnk h₁ hab.1 hab.2

theorem order_jump {j k : L} (hij : Adj Y i j) (hik : Adj Y i k) :
    tick (s.prior i (s.follow i j hij) k) - tick (s.prior i j k) =
      (if j=k then (1:ℤ) else 0) -
      (if (s.index i ⟨j,hij⟩).val = 0 then (1:ℤ) else 0) := by
  have h := turn_delta (s.index i ⟨j,hij⟩) (s.index i ⟨k,hik⟩)
  simpa only [← s.index_pred, s.index_lt, Equiv.apply_eq_iff_eq, show (⟨j,hij⟩ : Ray Y i) = ⟨k,hik⟩ ↔ j=k from Subtype.ext_iff,
    follow, tick] using! h

end T22.FaceDraw.Seed
