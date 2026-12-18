import T22.LocalStrongGroup

/-! A successful numerical replay implies all pair comparisons needed
by the angular forest. Both children of each cut cover the cut itself. -/
namespace T22.Strong
open Rank Rank.Labels Packed Packed.Fast CAP
open scoped RealInnerProductSpace
noncomputable section

def Includes (Y : Config) (q : ℕ) (l u : Range) : Prop :=
  ∀ i j, i < j → Bern.grid 64 (Bern.tag q i j) (l i j) ≤ ‖Y i-Y j‖ ∧
    ‖Y i-Y j‖ ≤ Bern.grid 64 (Bern.tag q i j) (u i j)

def Tree.Cubes (q : ℕ) : Tree → Prop
 | .leaf L => L.CubeCheck q
 | .cut _ _ _ a b => a.Cubes q ∧ b.Cubes q

variable {Y : Config} {q tags : ℕ} {l u : Range}

theorem Includes.split (h : Includes Y q l u) (i j : Label) (k : ℕ) :
    Includes Y q l (setCut u i j k) ∨ Includes Y q (setCut l i j k) u :=
  (le_total ‖Y i-Y j‖ (Bern.grid 64 (Bern.tag q i j) k)).elim
    (fun hp => .inl fun a b ha =>
      ⟨(h a b ha).1, if he : a = i ∧ b = j then by
        simpa [setCut,he.1,he.2] using hp
      else by simpa only [setCut,Bool.and_eq_true,Nat.beq_eq,← Fin.ext_iff,if_neg he]
        using (h a b ha).2⟩)
    (fun hp => .inr fun a b ha =>
      ⟨if he : a = i ∧ b = j then by simpa [setCut,he.1,he.2] using hp
      else by simpa only [setCut,Bool.and_eq_true,Nat.beq_eq,← Fin.ext_iff,if_neg he]
        using (h a b ha).1, (h a b ha).2⟩)

theorem tag_at (h : tagOk q tags = true) {i j : Label} (hi : i < j) :
    tagAt tags i j = Bern.tag q i j :=
  Nat.eq_of_beq_eq_true ((Bool.or_eq_true_iff.mp (allPairs_sound h i j)).resolve_left
    (by simp [Nat.blt_eq,Fin.lt_def.mp hi]))

private theorem unpack_seven (g : Fin 7 → ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (frcN (g 0) fun a => frcN (g 1) fun b => frcN (g 2) fun c =>
      frcN (g 3) fun d => frcN (g 4) fun e => frcN (g 5) fun f' =>
        frcN (g 6) fun g' => f a b c d e f' g') = f (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) := by
  simp only [Fast.force]

theorem leaf_unpack {L : Leaf} {w : ℕ} (h : leafOK L tags w l u = true) :
    allPairs (edgeOK L tags w l u (angular.G L.factors 0) (angular.G L.factors 1)
      (angular.G L.factors 2) (angular.G L.factors 3) (angular.G L.factors 4)
      (angular.G L.factors 5) (angular.G L.factors 6)) = true :=
  (unpack_seven (angular.G L.factors)
    (fun a b c d e f g => allPairs (edgeOK L tags w l u a b c d e f g))).symm.trans h

private theorem offset_sound (x y : ℕ)
    (he : (Nat.ble (Nat.add x 4611686035607257088) (Nat.add y 2361183241434822606848)) = true) :
    (x:ℝ) - 2361183241434822606848 ≤ (y:ℝ) - (2^62 + 2^34) :=
  have hh : x + 4611686035607257088 ≤ y + 2361183241434822606848 := Nat.ble_eq.mp he
  have hr := Nat.cast_le (α := ℝ) |>.mpr hh
  by push_cast at hr; linarith only [hr]

private theorem extract (x z : ℕ) (h : (frcN z fun y => Nat.blt y bad &&
    Nat.ble (Nat.add x 4611686035607257088) (Nat.add y 2361183241434822606848)) = true) :
    z < bad ∧ (x:ℝ) - 2361183241434822606848 ≤ (z:ℝ) - (2^62 + 2^34) :=
  have he := Bool.and_eq_true_iff.mp ((Fast.force _ _).symm.trans h)
  ⟨Nat.blt_eq.mp he.1,offset_sound _ _ he.2⟩

theorem leaf_price {L : Leaf} {w : ℕ}
    (tagged : tagOk q tags = true) (h : leafOK L tags w l u = true)
    {i j : Label} (hi : i < j) (hn : edge q i j = false) :
    let z := angular.pair L.factors 64 (Bern.tag q i j) i j (l i j) (u i j)
      (slot 10 w (index i j))
    z < bad ∧ L.credit i j ≤ (z:ℝ) - (2^62 + 2^34) :=
  have ht := tag_at tagged hi
  have h0 : Bern.tag q i j ≠ 0 := by simp [Bern.tag,hn]
  have hh := allPairs_sound (leaf_unpack h) i j
  have hfalse : ¬((!Nat.blt i.val j.val || Nat.beq (tagAt tags i j) 0) = true) := by
    simp [Nat.blt_eq.mpr (Fin.lt_def.mp hi),ht,Nat.beq_eq,h0]
  have he := (Bool.or_eq_true_iff.mp hh).resolve_left hfalse
  have he' := extract (unpackC L i j)
    (angular.pair L.factors 64 (tagAt tags i j) i j (l i j) (u i j) (slot 10 w (index i j))) he
  (show tagAt tags i j = Bern.tag q i j from ht) ▸ he'

theorem tree_sound (hs : Census.State Y q) (hp : Price.Compatible Y q) (hf : Census.Full Y q)
    (ha : Angles q Y) (tagged : tagOk q tags = true) :
    ∀ (t : Tree) (w : Hints) (l u : Range), t.replay tags w l u = true →
      t.ok = true → t.Cubes q → Includes Y q l u → 185.28753615 < energy Y
  | .leaf L, .leaf data, l, u, hr, ho, hc, hu =>
    L.bound q Y hs.minimal.1 hs.toValidCounts
      (fun i j e => ⟨hf i j e, hs.cap i j (Price.different e)⟩) ha ho hc <|
      fun i j hij he =>
        have hb := leaf_price (L := L) (w := data) (l := l) (u := u) tagged hr hij he
        have hz := angular.pair_bound L.factors hs.minimal.1 i j (Or.inr rfl)
          (Bern.tag_lt hp hf i j) (hu i j hij).1 (hu i j hij).2 hb.1
        by rw [L.price_eq Y hs.minimal.1,Leaf.residual,regroup]
           exact sub_nonneg.mpr (hb.2.trans hz)
  | .cut i j k a b, .cut x y, l, u, hr, ho, hc, hu =>
    let hm := Bool.and_eq_true_iff.mp hr
    let ht := Bool.and_eq_true_iff.mp ho
    (hu.split i j k).elim
      (tree_sound hs hp hf ha tagged a x l (setCut u i j k) hm.1 ht.1 hc.1)
      (tree_sound hs hp hf ha tagged b y (setCut l i j k) u hm.2 ht.2 hc.2)
  | .cut _ _ _ _ _, .leaf _, _, _, hr, _, _, _ => (Bool.false_ne_true hr).elim
  | .leaf _, .cut _ _, _, _, hr, _, _, _ => (Bool.false_ne_true hr).elim

theorem Checked.excludes {t : Tree} (h : Checked q t)
    (hs : Census.State Y q) (hp : Price.Compatible Y q) (hf : Census.Full Y q)
    (ha : Angles q Y) (hn : Bern.Nonedges Y q)
    (ho : t.ok = true) (hc : t.Cubes q) : 185.28753615 < energy Y :=
  let ⟨_,w,ht,hw⟩ := h
  tree_sound hs hp hf ha ht t w start finish hw ho hc
    (fun _ _ => Bern.contains (Or.inr rfl) hs hp hf hn)

end
end T22.Strong
