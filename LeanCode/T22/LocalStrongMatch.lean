import T22.LocalStrongRapid
import T22.LocalStrongForestSound
import T22.DirectGather

/-! Equivalence of the lightweight natural-number evaluator and the
ordinary forest verifier. Column words are compared exactly. -/
namespace T22.Strong.Run
open CAP CAP.Enum Rank Rank.Labels Packed
noncomputable section

variable {q tags : ℕ}

theorem columns_eq : columns = Bern.cols 32 := by
  funext t
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | _+9 => rfl

theorem neigh_ok (hq : q < 2^234) (i : Label) :
    neigh q i = Direct.Fast.nbr q i := Direct.Wide.neigh_eq hq i

theorem tag_sound (h : checkTags q tags = true) : tagOk q tags = true :=
  let ⟨hg,hp⟩ := Bool.and_eq_true_iff.mp h
  have hq : q < 2^234 := (Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _)
  have e (i j : Label) (hij : i < j) : tagAt tags i j = Bern.tag q i j :=
    have hc : edge q i j = Nat.beq (Nat.land 1 (Nat.shiftRight q (pos i j))) 1 :=
      show edge q i j = Rank.Labels.upper q i j from if_pos (Nat.blt_eq.mpr hij)
    have hn : PSD.dotP 8 22 (Nat.land (neigh q i) (neigh q j)) (ones 8 22) = common q i j := by
      rw [neigh_ok hq,neigh_ok hq]
      exact Direct.Fast.common_eq' q i j
    have ht := Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp
      ((allBelow_iff _ _).mp hp j j.isLt) i hij)
    by simpa only [tagAt, Bern.tag, hc, hn, Nat.add_comm 1, Nat.succ_eq_add_one] using! ht
  have hs (i j : Label) :
      (!Nat.blt i j || Nat.beq (tagAt tags i j) (Bern.tag q i j)) = true :=
    if hij : i < j then by simp [e i j hij]
    else by simp [show Nat.blt i j = false from
      Bool.eq_false_iff.mpr fun hh => hij (Nat.blt_eq.mp hh)]
  (allBelow_iff _ 22).mpr fun i _ =>
    (allBelow_iff _ 22).mpr fun j _ => hs (vertex i) (vertex j)

def atFin (p : Range) : Strong.Range := fun i j => p i j

theorem ticket_eq (t w : ℕ) (l u : Range) (a b c d e f g i j : ℕ) (hi : i < 22) (hj : j < 22) :
    ticket t w l u a b c d e f g i j =
      Ordinary.ticket t w (atFin l) (atFin u) a b c d e f g i j := by
  simp only [ticket,Ordinary.ticket,atFin,vertex,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
    Fast.force,columns_eq]

theorem tot_eq {f g : ℕ → ℕ} (n : ℕ) (h : ∀ i, i < n → f i = g i) : tot f n = tot g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ Nat.add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem grams_eq (t w : ℕ) (l u : Range) (a b c d e f g : ℕ) :
    checkGrams t w l u a b c d e f g =
      Ordinary.checkGrams t w (atFin l) (atFin u) a b c d e f g :=
  have h := tot_eq (f := fun i => tot (ticket t w l u a b c d e f g i) 22)
    (g := fun i => tot (Ordinary.ticket t w (atFin l) (atFin u) a b c d e f g i) 22)
    22 (fun i hi => tot_eq 22 fun j hj => ticket_eq t w l u a b c d e f g i j hi hj)
  by rw [checkGrams,Fast.force,h]; rfl

private theorem custom (a b c d e f g : ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (he : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇, F x₁ x₂ x₃ x₄ x₅ x₆ x₇ = G x₁ x₂ x₃ x₄ x₅ x₆ x₇) :
    (frcN a fun x₁ => frcN b fun x₂ => frcN c fun x₃ => frcN d fun x₄ =>
      frcN e fun x₅ => frcN f fun x₆ => frcN g fun x₇ => F x₁ x₂ x₃ x₄ x₅ x₆ x₇) =
    (frcN a fun x₁ => frcN b fun x₂ => frcN c fun x₃ => frcN d fun x₄ =>
      frcN e fun x₅ => frcN f fun x₆ => frcN g fun x₇ => G x₁ x₂ x₃ x₄ x₅ x₆ x₇) :=
  by simp only [he]

private theorem gram_eq : biasedGram = Fast.biasedGram := rfl

private theorem forced_gram (n : ℕ) (p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (frcN (biasedGram n 0 12) fun a => frcN (biasedGram n 12 5) fun b =>
      frcN (biasedGram n 17 5) fun c => frcN (biasedGram n 22 3) fun d =>
        frcN (biasedGram n 25 3) fun e => frcN (biasedGram n 28 4) fun f =>
          frcN (biasedGram n 32 4) fun g => p a b c d e f g) =
    (frcN (Fast.sieve.G n 0) fun a => frcN (Fast.sieve.G n 1) fun b =>
      frcN (Fast.sieve.G n 2) fun c => frcN (Fast.sieve.G n 3) fun d =>
        frcN (Fast.sieve.G n 4) fun e => frcN (Fast.sieve.G n 5) fun f =>
          frcN (Fast.sieve.G n 6) fun g => p a b c d e f g) := by
  simp only [gram_eq]
  rfl

theorem leaf_eq (t n w : ℕ) (l u : Range) :
    checkLeaf t n w l u = Ordinary.checkLeaf t n w (atFin l) (atFin u) :=
  (forced_gram n (checkGrams t w l u)).trans <|
    custom (Fast.sieve.G n 0) (Fast.sieve.G n 1) (Fast.sieve.G n 2) (Fast.sieve.G n 3) (Fast.sieve.G n 4)
      (Fast.sieve.G n 5) (Fast.sieve.G n 6) (checkGrams t w l u) (Ordinary.checkGrams t w (atFin l) (atFin u)) (grams_eq t w l u)

end
end T22.Strong.Run
