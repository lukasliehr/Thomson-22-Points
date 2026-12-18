import T22.ForceHoleForce

/-! Add ordinary pairs and triangles once each, including the pole-root
and pole-endpoint angular squares and all signed force contributions. -/
namespace T22.ForceHole
open Force Finset
open ForceCross (scaled)
open Rank (pairs)
open Rank.TripleSum (triples shares shareSum rootPair rootMixed)
noncomputable section

def pay (Y : Config) (i j _ : Label) := ordinary (gram Y i j) / 20

theorem pay_total (Y : Config) {i j : Label} (h : i < j) :
    shareSum (pay Y) i j = ordinary (gram Y i j) :=
  have he : (univ.filter fun k : Label => i ≠ k ∧ j ≠ k) = others i j :=
    by ext k; simp [others,and_comm,eq_comm]
  by rw [shareSum, ← sum_filter, he]; simp [pay,others_card h.ne]; ring

theorem main_pair {Y : Config} {p : V} (ha : admissible Y) (hp : ‖p‖ = 1)
    (hb : Boxes Y) (ht : Pole Y p) (h2 : twoBound) {i j : Label} (h : i < j) :
    shareSum (pay Y) i j + roots Y p i j + colPair Y p i j ≤
      ‖Y i - Y j‖⁻¹ + adjustment Y p i j + (-scaled C2) :=
  have he := h2 _ _ _ (ht i) (ht j) (hb i j h.ne) (ForceBern.sphere_det hp (ha.2 i) (ha.2 j))
  have hf := (gain ha h.ne (hb i j h.ne)).trans_eq (force_on_pair ha h).symm
  have h₁ := special_bound ha hp hb ht h.ne
  have h₂ := special_bound ha hp hb ht h.ne'
  by
    rw [pay_total _ h]
    simp only [ordinary, roots,rootPair,colPair,adjustment,two,capTerm,diagonal,
      spread,special,atPole,tri,if_true,if_neg h.ne,if_neg h.ne',gram_one ha,gram_symm Y j i,rho] at he hf h₁ h₂ ⊢
    linarith only [he,hf,h₁,h₂]

theorem root_cross {Y : Config} (ha : admissible Y) (hb : Boxes Y)
    {i j k : Label} (hij : i ≠ j) (hik : i ≠ k) :
    tri Y i j k + tri Y i k j + ordForce Y i j k + ordForce Y i k j ≤
      cross (gram Y i j) (gram Y i k) (gram Y j k) :=
  have h := ord_bound ha hb hik hij
  by
    rw [gram_symm Y k j] at h
    simp only [tri,if_neg hij,if_neg hik,gram_symm Y k j,cross,
      Kswap false false false (gram Y i k) (gram Y i j)]
    linarith only [h,ord_bound ha hb hij hik]

theorem main_triple {Y : Config} (ha : admissible Y) (hb : Boxes Y) (h3 : threeBound)
    {i j k : Label} (ij : i < j) (jk : j < k) :
    scaled C3 + rootMixed (tri Y) i j k ≤
      shares (pay Y) i j k + -rootMixed (ordForce Y) i j k :=
  have ik := ij.trans jk
  have h := h3 _ _ _ (hb i j ij.ne) (hb i k ik.ne) (hb j k jk.ne) (ForceBern.gram_det ha i j k)
  have h₁ := root_cross ha hb ij.ne ik.ne
  have h₂ := root_cross ha hb ij.ne' jk.ne
  have h₃ := root_cross ha hb ik.ne' jk.ne'
  by
    simp only [gram_symm Y j i, gram_symm Y k i, gram_symm Y k j] at h₂ h₃
    unfold three at h
    unfold shares pay rootMixed
    linarith only [h,h₁,h₂,h₃]

theorem aggregate {Y : Config} {p : V} (hy : admissible Y) (hs : Stationary Y)
    (hc : Cap Y 0.795) (hp : ‖p‖ = 1) (h : ∀ i, dot Y p i ≤ 0.817)
    (h2 : twoBound) (h3 : threeBound) :
    185.2887219475 < energy Y :=
  have hb := boxes_of hy hc
  have ht := pole_of hy hp h
  have row := ForceLocal.account (Y := Y) (pay Y) (rootMixed (tri Y)) (fun _ _ _ => scaled C3)
    (fun i j k => -rootMixed (ordForce Y) i j k)
    (roots Y p) (colPair Y p) (adjustment Y p) (fun _ _ => -scaled C2) 0 0
    (roots_pos hy hp) (by simpa only [zero_add] using col_pos hy hp)
    (fun _ _ hij => main_pair hy hp hb ht h2 hij)
    (fun _ _ _ hij hjk => main_triple hy hb h3 hij hjk)
  by rw [Rank.TripleSum.triples_constant, pairs_const] at row
     linarith only [row, total, force_adjust hs p]

end
end T22.ForceHole
