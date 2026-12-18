import T22.LocalStrongMatch

/-! Each successful step either proves the angularly unrestricted energy
inequality or identifies the entire graph6 record in the 63-row list. -/
namespace T22.Strong.Run
open CAP Rank Rank.Labels Packed Census
noncomputable section

variable {q tags : ℕ} {Y : Config}

theorem run_sound (hs : State Y q) (hp : Price.Compatible Y q) (hf : Full Y q)
    (ha : tagOk q tags = true) :
    ∀ (t : Tree) (l u : Range), run tags t l u = true →
      Ordinary.Contains q Y (atFin l) (atFin u) → ceiling < energy Y
  | .leaf n w, l, u, ok, hr =>
      Ordinary.leaf_sound hs hp hf ha hr ((leaf_eq tags n w l u).symm.trans ok)
  | .cut i j k a b, l, u, ok, hr =>
    have hv : ((Nat.blt i 22 = true ∧ Nat.blt j 22 = true) ∧
        run tags a l (setCut u i j k) = true) ∧ run tags b (setCut l i j k) u = true := by
      simpa only [run,Bool.and_eq_true] using ok
    have hi := Nat.blt_eq.mp hv.1.1.1
    have hj := Nat.blt_eq.mp hv.1.1.2
    (hr.split ⟨i,hi⟩ ⟨j,hj⟩ k).elim
      (run_sound hs hp hf ha a l (setCut u i j k) hv.1.2)
      (run_sound hs hp hf ha b (setCut l i j k) u hv.2)

theorem step_sound (hs : State Y q) (hp : Price.Compatible Y q) (hf : Full Y q)
    (hn : Bern.Nonedges Y q) : ∀ a : Action, step q a = true → Census.sieve.has q
  | .refer i, ok =>
    let ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp ok
    ⟨i,Nat.blt_eq.mp hL,(Nat.beq_eq.mp hR).symm⟩
  | .box _tags t, ok =>
    let ⟨ha,ho⟩ := Bool.and_eq_true_iff.mp ok
    let he := run_sound hs hp hf (tag_sound ha) t low high ho
      (fun _ _ => Bern.contains (Or.inl rfl) hs hp hf hn)
    (he.not_ge hs.bound).elim

theorem scan_sound (a : List Action) (i k : ℕ) (hi : i ≤ k) (hk : k < i + a.length)
    (h : scan a i = true) : ∃ t, step (fullLeft.row k) t = true := by
  induction a generalizing i with
  | nil => simp at hk; omega
  | cons b t ih =>
    have he : step (fullLeft.row i) b = true ∧ scan t (i+1) = true :=
      by simpa only [scan,Fast.force,Bool.and_eq_true] using! h
    exact if e : i = k then ⟨b,e ▸ he.1⟩ else
      ih (i+1) (by omega) (by simp only [List.length_cons] at hk; omega) he.2

theorem Proved.retained {i n k : ℕ} (h : Proved i n) (hi : i ≤ k) (hk : k < i+n)
    (hs : State Y (fullLeft.row k)) (hp : Price.Compatible Y (fullLeft.row k))
    (hf : Full Y (fullLeft.row k)) (hn : Bern.Nonedges Y (fullLeft.row k)) :
    Census.sieve.has (fullLeft.row k) :=
  let ⟨a,ha,g⟩ := h
  let ⟨t,ht⟩ := scan_sound a i k hi (ha.symm ▸ hk) g
  step_sound hs hp hf hn t ht

theorem retain (h : Proved 0 21575) (hs : State Y q) (hp : Price.Compatible Y q)
    (hf : Full Y q) (hn : Bern.Nonedges Y q) : fullLeft.has q → Census.sieve.has q :=
  fun hm =>
    let ⟨k,hk,eq⟩ := hm
    by subst q; exact h.retained (Nat.zero_le k) hk hs hp hf hn

end
end T22.Strong.Run
