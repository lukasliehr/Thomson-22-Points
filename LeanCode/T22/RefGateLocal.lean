import T22.RefGateMode

noncomputable section
namespace T22.Labelled.Seal.Gates
open Price Rank.Labels

variable (g : Gates) {Y : Config} {i j : Label}

def bit (a : Bool) : ℤ := if a then 1 else 0

def bill (r : ℕ) (a b c d e : Bool) : ℤ :=
  alpha r 0 * bit a + alpha r 1 * bit b + alpha r 2 * bit c +
  alpha r 3 * bit d + alpha r 4 * bit e

def feasibleCheck (r : ℕ) (i j : Label) : Prop :=
  g.paths i j (fst r) (snd r) ∧
  ∀ a b c d e : Bool, g.possible i j (fst r) (snd r) a b c d e →
    0 ≤ g.cost i j (missed (fst r) (snd r) a b c d) + bill r a b c d e

instance (r : ℕ) (i j : Label) : Decidable (g.feasibleCheck r i j) :=
  by unfold feasibleCheck; infer_instance

def localCheck (p : Plan) (i j : Label) : Prop :=
  if edge g.q i j then ∀ k : Fin 3, g.cost i j k.val = 0
  else if cell p i j = 0 then ∀ k : Fin 4, g.cost i j k.val = 0
  else g.feasibleCheck (cell p i j) i j

instance (p : Plan) (i j : Label) : Decidable (g.localCheck p i j) :=
  by unfold localCheck; infer_instance

def slotNo (i j : Label) := (min i j).val * 22 + (max i j).val

def price (f : ℕ → ℤ) (i j : Label) : ℤ := if edge g.q i j then f (slotNo i j) else 0

def charge (p : Plan) (f : ℕ → ℤ) (i j : Label) : ℤ :=
  if edge g.q i j then -(g.cost i j 3) * g.price f i j
  else
    let r := cell p i j
    if r = 0 then 0 else
    let u := fst r
    let v := snd r
    alpha r 0 * g.price f u i + alpha r 1 * g.price f u j + alpha r 2 * g.price f v i +
    alpha r 3 * g.price f v j + alpha r 4 * g.price f u v

def state (Y : Config) (n : ℕ) := bit (g.mark Y (vertex (n/22)) (vertex n))

theorem decode (i j : Label) :
    vertex ((i.val*22+j.val)/22) = i ∧ vertex (i.val*22+j.val) = j :=
  ⟨Fin.ext (by simp [vertex, Nat.mul_comm i.val, Nat.add_comm (22*i.val),
      Nat.add_mul_div_left, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt]),
   Fin.ext (by simp [vertex,Nat.mod_eq_of_lt j.isLt])⟩

theorem recovered (Y : Config) (i j : Label) : g.price (g.state Y) i j = bit (g.mark Y i j) :=
  if e : edge g.q i j = true then
    have dec := decode (min i j) (max i j)
    have sym : g.mark Y j i = g.mark Y i j :=
      Bool.eq_iff_iff.mpr ((g.isMark _ _ _).trans (reverse.trans (g.isMark _ _ _).symm))
    by rw [price,if_pos e,state,slotNo,dec.1,dec.2]
       exact (le_total i j).elim (fun h => by rw [min_eq_left h,max_eq_right h])
         (fun h => by rw [min_eq_right h,max_eq_left h,sym])
  else
    have m := Bool.eq_false_iff.mpr (fun r => e (inserted.mp ((g.isMark Y i j).mp r)).1)
    by rw [price,if_neg e,m]; rfl

theorem local_nonneg (p : Plan) (s : Moment.Marked.Setup Y g.q g.word)
    (lt : i < j) (ok : g.localCheck p i j) :
    0 ≤ g.cost i j (mode Y g.q i j) + g.charge p (g.state Y) i j :=
  if he : edge g.q i j = true then
    have h : ∀ k : Fin 3, g.cost i j k.val = 0 := by simpa only [localCheck,if_pos he] using ok
    have hm : Price.lost g.q (actual Y g.q) i j < 3 :=
      have e := Price.lost_eq s.s i j
      have e' := s.s.adj i j lt he
      by omega
    by rw [charge,if_pos he,g.recovered,mode]
       by_cases inserted : j ∈ actual Y g.q i
       · rw [if_pos inserted,(g.isMark _ _ _).mpr inserted]
         simp [bit]
       · have f : g.mark Y i j = false := Bool.eq_false_iff.mpr (mt (g.isMark _ _ _).mp inserted)
         rw [if_neg inserted,f,h ⟨_,hm⟩]
         simp [bit]
  else
    if zero : cell p i j = 0 then
      have h : ∀ k : Fin 4, g.cost i j k.val = 0 :=
        by simpa only [localCheck,if_neg he,if_pos zero] using ok
      have hn : g.cost i j (mode Y g.q i j) = 0 :=
        if e : mode Y g.q i j < 4 then h ⟨_,e⟩ else by rw [cost,if_neg e]
      by rw [hn,charge,if_neg he,if_pos zero,add_zero]
    else
      have h : g.feasibleCheck (cell p i j) i j :=
        by simpa only [localCheck,if_neg he,if_neg zero] using ok
      have eq := g.missed_eq Y h.1
      by simpa only [charge,if_neg he,if_neg zero,g.recovered,eq,bill] using
        h.2 _ _ _ _ _ (g.feasible s lt.ne h.1)

end T22.Labelled.Seal.Gates
