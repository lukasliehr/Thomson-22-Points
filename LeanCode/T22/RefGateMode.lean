import T22.RefGateBase

noncomputable section
namespace T22.Labelled.Seal.Gates
open Price Finset Rank.Labels

variable (g : Gates) {Y : Config} {i j u v : Label}

def missed (u v : Label) (a b c d : Bool) :=
  (a || b).toNat + if u = v then 0 else (c || d).toNat

def hit (Y : Config) (i j u : Label) : Bool := g.mark Y u i || g.mark Y u j

theorem hit_iff (Y : Config) (i j u : Label) :
    g.hit Y i j u = true ↔ i ∈ actual Y g.q u ∨ j ∈ actual Y g.q u :=
  by rw [hit,Bool.or_eq_true,g.isMark,g.isMark]

theorem lost_set (Y : Config) (hp : g.paths i j u v) :
    lostSet g.q (actual Y g.q) i j =
      (if g.hit Y i j u then {u} else ∅) ∪
      (if u ≠ v ∧ g.hit Y i j v then {v} else ∅) :=
  let ⟨_,ui,uj,vi,vj,all⟩ := hp
  Finset.ext fun x => Iff.intro
    (fun hx =>
      let ⟨e,f,h⟩ := mem_lost.mp hx
      (all x e f).elim
        (fun hu => mem_union.mpr <| Or.inl <| by
          subst x
          rw [if_pos ((g.hit_iff _ _ _ _).mpr h)]; exact mem_singleton_self u)
        (fun hv =>
          if he : u = v then mem_union.mpr <| Or.inl <| by
            subst x; subst v
            rw [if_pos ((g.hit_iff _ _ _ _).mpr h)]; exact mem_singleton_self u
          else mem_union.mpr <| Or.inr <| by
            subst x
            rw [if_pos ⟨he,(g.hit_iff _ _ _ _).mpr h⟩]; exact mem_singleton_self v))
    (fun hx => (mem_union.mp hx).elim
      (fun h =>
        if e : g.hit Y i j u = true then
          have he : x = u := mem_singleton.mp (by rw [if_pos e] at h; exact h)
          he.symm ▸ mem_lost.mpr ⟨ui,uj,(g.hit_iff _ _ _ _).mp e⟩
        else False.elim (by rw [if_neg e] at h; exact notMem_empty _ h))
      (fun h =>
        if e : u ≠ v ∧ g.hit Y i j v = true then
          have he : x = v := mem_singleton.mp (by rw [if_pos e] at h; exact h)
          he.symm ▸ mem_lost.mpr ⟨vi,vj,(g.hit_iff _ _ _ _).mp e.2⟩
        else False.elim (by rw [if_neg e] at h; exact notMem_empty _ h)))

theorem missed_eq (Y : Config) (hp : g.paths i j u v) :
    mode Y g.q i j =
      missed u v (g.mark Y u i) (g.mark Y u j) (g.mark Y v i) (g.mark Y v j) :=
  have ne : j ∉ actual Y g.q i :=
    fun h => Bool.false_ne_true (hp.1.symm.trans (inserted.mp h).1)
  by rw [mode,if_neg ne,lost,g.lost_set Y hp,missed,← hit,← hit]
     by_cases e : u = v
     · cases hu : g.hit Y i j u <;> simp [e]
     · cases hu : g.hit Y i j u <;> cases hv : g.hit Y i j v <;> simp [e]

end T22.Labelled.Seal.Gates
