import T22.MomentScreenPack

/-! Vertical counting for a packet of adjacency words. The leftmost
position in every graph6 word is the entry (0,1); the unused final
positions are filled with zeros. -/
noncomputable section
namespace T22.Split.Filter18
open Finset CAP Layers T22.Rank.Labels

def padded (w q j : ℕ) := slot w q j <<< (234-w)

def atUpper (w m q u v : ℕ) :=
  let p := addr u v
  if Nat.ble (234-w) p then (q >>> (p-(234-w))) &&& ones w m else 0

def lane (w m q u v : ℕ) :=
  if Nat.blt u v then atUpper w m q u v
  else if Nat.blt v u then atUpper w m q v u else 0

def rowDegrees (w m q u : ℕ) := listSum (lane w m q u) 22
def levels (w m q a : ℕ) :=
  listSum (fun i => ((rowDegrees w m q i + (64-a)*ones w m) >>> 6) &&& ones w m) 22

def num (G : AdjTable) (a : ℕ) := (univ.filter fun i => a ≤ (hood G i).card).card
def same (G : AdjTable) (a : ℕ) := (univ.filter fun i => (hood G i).card = a).card

theorem upper_eq (w m q u v : ℕ) :
    atUpper w m q u v = packSum w m fun j => (upper (padded w q j) u v).toNat := by
  simp only [atUpper,padded,upper_test,Nat.testBit_shiftLeft,addr,Nat.ble_eq]
  split
  · rename_i h
    rw [plane_eq _ _ (show 233-(u+v*(v-1)/2)-(234-w) < w by omega)]
    simp [h]
  · rename_i h
    simp [h,packSum]

theorem entry_eq (w m q : ℕ) (i j : Vertex) :
    lane w m q i.val j.val =
    packSum w m fun n => (edge (padded w q n) i j).toNat := by
  simp only [lane,edge]
  by_cases h : Nat.blt i.val j.val
  · simp only [h,if_true,upper_eq]
  · simp only [h,Bool.false_eq_true,if_false]
    cases e : Nat.blt j.val i.val
    · simp [packSum]
    · simp only [Bool.true_and,if_true,upper_eq]

theorem degree_eq (w m q : ℕ) (i : Vertex) :
    rowDegrees w m q i.val =
      packSum w m fun j => (hood (edge (padded w q j)) i).card := by
  rw [rowDegrees,sum_univ]
  simp only [entry_eq]
  rw [←packSum_sum]
  apply packSum_congr
  intro j _
  have e (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [e,sum_boole,Nat.cast_id,hood]

theorem levels_eq {w a : ℕ} (m q : ℕ) (hw : 6 < w) (ha : a ≤ 64) :
    levels w m q a = packSum w m fun j => num (edge (padded w q j)) a := by
  rw [levels,sum_univ]
  have e (i : Vertex) : (rowDegrees w m q i.val + (64-a)*ones w m) >>> 6 &&& ones w m =
      packSum w m fun j => if a ≤ (hood (edge (padded w q j)) i).card then 1 else 0 := by
    rw [degree_eq]
    exact ge_eq m hw ha (fun j _ => (card_le_univ _).trans_lt (by decide))
  simp only [e]
  rw [←packSum_sum]
  simp only [sum_boole,Nat.cast_id,num]

theorem num_le (G : AdjTable) (a : ℕ) : num G a ≤ 22 :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem same_le (G : AdjTable) (a : ℕ) : same G a ≤ 22 :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem num_succ (G : AdjTable) (a : ℕ) : num G a = same G a + num G (a+1) := by
  have h (i : Vertex) :
      (if a ≤ (hood G i).card then 1 else (0:ℕ)) =
      (if (hood G i).card = a then 1 else 0) + (if a+1 ≤ (hood G i).card then 1 else 0) := by
    split_ifs <;> omega
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,same,num] using
    sum_congr (s₁ := univ) rfl fun i _ => h i

theorem equals_eq {w a : ℕ} (m q : ℕ) (hw : 6 < w) (ha : a < 64) :
    levels w m q a - levels w m q (a+1) =
      packSum w m fun j => same (edge (padded w q j)) a := by
  rw [levels_eq m q hw ha.le,levels_eq m q hw ha]
  simp only [num_succ _ a,packSum_add,Nat.add_sub_cancel]

end T22.Split.Filter18
