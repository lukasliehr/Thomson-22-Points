import T22.RankCensusLimit

/-! Cyclic records extended with two parent-marker tickets and
a joint-count ticket. The short cyclic encoding keeps the 26-bit
destination tags and the existing proof of each priority hint. -/
noncomputable section
namespace T22.Split.LowRank
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (Agrees extend)

def mark (q : ℕ) (R : Ring) (k : ℕ) :=
  Nat.ble 7 (population (parent q (R.order.fn (vertex k))))

def admit (B count : ℕ) (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ) :=
  frcN (tag R s r) fun w =>
    if Nat.blt w 67108861 then Sym.extra count b q n i R s r
    else if Nat.beq w 67108863 then mark q R s
    else if Nat.beq w 67108862 then mark q R r
    else over B (Nat.succ n) (activeRows q n i R s r)

variable {B n q s r count : ℕ} {i : Vertex} {R : Ring} {b : Flat}
variable {p : Equiv.Perm Vertex}

theorem same (h : Agrees R p) (hs : s < R.d) (hr : r < R.d) :
    admit B count b q n i (extend R p) s r = admit B count b q n i R s r := by
  simp only [admit,Sym.forced,Sym.extra_eq,Five.same h hs hr,Short.tag_ext,
    mark,Short.head_eq h hs,Short.head_eq h hr,Short.actual]

theorem skip (hq : layout q = true) (hn : n < 22) (hi : i.val < n)
    (hc : cycles q n i R = true) (hp : prefixOK R = true)
    (hs : s+2 ≤ r) (hr : r < R.d)
    (best : Best (newEdge q n i R s r) i (vertex n))
    (cap : Layers.Budget (newEdge q n i R s r) (n+1))
    (pv : Pivot (fours (edge q)) n (newEdge q n i R s r) i (vertex n))
    (free : Vacant q n)
    (ok : admit B (fourCount (parent q)) b q n i R s r = true) :
    ∃ t, Same (newEdge q n i R s r) (edge t) ∧ Target B (n+1) b t := by
  have arc : SliceArc q n i R s r := ⟨free,hn,hi,hc,hs,hr⟩
  simp only [admit,Sym.forced,Sym.extra_eq] at ok
  split at ok
  · obtain ⟨t,ht,h⟩ := Five.skip hq hn hi hc hp hs hr best cap pv free ok
    exact ⟨t,h,.inl ht⟩
  · apply impossible free hn hi hc hr
    split at ok
    · exact raise_marker arc hq (.inl rfl) ok
    · split at ok
      · exact raise_marker arc hq (.inr rfl) ok
      · rw [← rows_ok hq hn hi hc hp hs hr]
        exact over_sound ok

end T22.Split.LowRank
#print axioms T22.Split.LowRank.skip
