import T22.SiteFast

/-! The transposed matrix uses degree/shift labels as indices. The
table is validated for both label orders. No adjacency or price is
assumed to be symmetric as part of the input. -/
noncomputable section
namespace T22.Site.Fast
open CAP CAP.Enum Rank Rank.Labels Rank.Direct.Fast Rank.Direct.Wide

def atCost (d f a b e c : ℕ) :=
  Nat.land (Nat.shiftRight (page (4*f+b)) (Nat.add (Nat.mul 360 (4*d+a))
    (Nat.add (Nat.mul 270 e) (Nat.mul 30 c)))) 1073741823

def atBase (d f a b e c : ℕ) :=
  if d ≤ f then cell (key e d f c) a b else cell (key e f d c) b a

def check (d f a b e c : ℕ) := Nat.beq (atCost d f a b e c) (atBase d f a b e c)

def checkRow (d : ℕ) := allBelow (fun f => allBelow (fun a => allBelow (fun b =>
   (allBelow (fun c => check d f a b 0 c) (min d f + 5) && check d f a b 1 2)) 4) 4) 7

set_option maxHeartbeats 5000000 in
theorem table_ok : allBelow checkRow 7 = true := by decide +kernel

theorem lookup {d f a b e c : ℕ} (hd : d < 7) (hf : f < 7) (ha : a < 4) (hb : b < 4)
    (he : (e = 0 ∧ c ≤ min d f + 4) ∨ (e = 1 ∧ c = 2)) :
    atCost d f a b e c = atBase d f a b e c :=
  have hw := (allBelow_iff _ _).mp table_ok d hd
  have hx := (allBelow_iff _ _).mp hw f hf
  have hy := (allBelow_iff _ _).mp hx a ha
  have hz := (Bool.and_eq_true _ _).mp ((allBelow_iff _ _).mp hy b hb)
  Nat.beq_eq.mp (he.elim
    (fun z => z.1.symm ▸ (allBelow_iff _ _).mp hz.1 c (by omega))
    (fun z => z.1.symm ▸ z.2.symm ▸ hz.2))

theorem eq_count (x : ℕ) : pop x = count x := rfl

theorem label_eq {g : ℕ} (h : g < 2^234) (x : ℕ) (i : Label) :
    lbl g x i = label g x i :=
  by simp only [lbl,eq_count,neigh_eq h i,deg_eq,label]; rfl

theorem cost_eq {g : ℕ} (h : g < 2^234) (v : ValidCounts g) (x : ℕ)
    (i j : Label) (ij : i < j) : val g x i j = Site.cost g x i j :=
  have hi := v.deg i
  have hj := v.deg j
  have ea : edge g i j = Labels.upper g i j := by rw [edge,if_pos (Nat.blt_eq.mpr ij)]
  have hv := (kind_valid v ij).2.2
  have eq := lookup (d := degree g i-4) (f := degree g j-4) (by omega) (by omega)
    (pick_lt x i) (pick_lt x j) (e := (edge g i j).toNat) (c := common g i j)
    (by simp only [kind] at hv; omega)
  have fw (n : ℕ) (k : ℕ → ℕ) : frcN n k = k n := rfl
  by
    simp only [val, label_eq h, label, eq_count, neigh_eq h i, neigh_eq h j, common_eq',
      Site.cost, fw, classify_eq h i j ij, deg_eq, Nat.ble_eq, pairType]
    simp only [atCost, atBase, show degree g i - 4 ≤ degree g j - 4 ↔ degree g i ≤ degree g j by omega,
      ea,upper_eq,Nat.land_eq,Nat.shiftRight_eq] at eq ⊢
    exact (le_or_gt (degree g i) (degree g j)).elim
      (fun z => by simpa only [if_pos z,min_eq_left z,max_eq_right z] using eq)
      (fun z => by simpa only [if_neg z.not_ge,min_eq_right z.le,max_eq_left z.le] using eq)

theorem sum_eq {g : ℕ} (h : g < 2^234) (v : ValidCounts g) (x : ℕ) :
    sum g x = Site.total g x := by
  simp only [sum, Site.total, addUp_eq]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    cost_eq h v x (Fin.castLE j.isLt.le i) j i.isLt

theorem sound {g x : ℕ} (v : ValidCounts g) (h : passed g x = true) :
    Site.passed g x = true :=
  have hg : g < 2^234 :=
    (Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp h).1).trans_eq (Nat.one_shiftLeft _)
  by simpa only [Site.passed,passed,sum_eq hg v] using h

end T22.Site.Fast
