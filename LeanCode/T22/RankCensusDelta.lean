import T22.RankCensusLimit

/-! Only two markers and the two ends of the split can change
valence. This is an equality on the explicit split operation, including
the isolated positions. No triangulation assumption is needed. -/
noncomputable section
namespace T22.Split.LowRank
open Finset CAP CAP.Enum Rank.Labels Layers
variable {n q s r : ℕ} {i : Vertex} {R : Ring}
local notation "P" => edge q
local notation "G" => newEdge q n i R s r
local notation "a" => R.order.fn (vertex s)
local notation "b" => R.order.fn (vertex r)
local notation "v" => vertex n

variable (L : SliceArc q n i R s r)
include L

theorem oldDegree : (hood P i).card = R.d := by
  have h : (hood P i).card = (Ico 0 R.d).card :=
    L.card (fun j => by simp [L.link]) (fun _ h => (mem_Ico.mp h).2)
  simpa using h

theorem untouched {j : Vertex} (ji : j ≠ i) (jn : j ≠ v)
    (ja : j ≠ a) (jb : j ≠ b) :
    (hood G j).card = (hood P j).card := by
  have hs := L.hs
  have hr := L.hr
  have jn' : j.val ≠ n := fun e => jn (Fin.ext (e.trans L.fresh.symm))
  have hx (t : ℕ) (ht : t < R.d) (e : pos R j = t) :
      j = R.order.fn (vertex t) :=
    (R.order.perm L.valid).symm.injective (Fin.ext (e.trans (L.position ht).symm))
  have sj : pos R j ≠ s := fun h => ja (hx s (by omega) h)
  have rj : pos R j ≠ r := fun h => jb (hx r hr h)
  let z := fun (H : AdjTable) (k : Vertex) => if H j k = true then (1:ℕ) else 0
  have near : G j v = true ↔ s ≤ pos R j ∧ pos R j ≤ r := by
    simp [newEdge,L.fresh,jn',ji,Nat.ble_eq]
  have far : G j i = true ↔ pos R j < R.d ∧ ¬(s < pos R j ∧ pos R j < r) := by
    simp [newEdge,jn',L.hi.ne,ji,edge_sym q j i,L.link,Bool.eq_false_iff,Nat.blt_eq]
    omega
  have pair : z G i + z G v = z P i := by
    simp only [z,far,near,edge_sym q j i,L.link]
    split_ifs <;> omega
  have ne : i ≠ v := fun e => L.hi.ne ((congrArg Fin.val e).trans L.fresh)
  have each (k : Vertex) :
      z G k + (if k = i then z P i else 0) =
      z P k + (if k = i then z G i else 0) + (if k = v then z G v else 0) := by
    by_cases ki : k=i
    · simp [ki,ne,add_comm]
    by_cases kn : k=v
    · have e : z P v = 0 := by simp [z,L.free j]
      simp [kn,ne.symm,e]
    have t : k.val ≠ n := fun e => kn (Fin.ext (e.trans L.fresh.symm))
    have eq : G j k = P j k := by simp [newEdge,jn',t,ji,ki]
    simp [ki,kn,z,eq]
  have total (H : AdjTable) : ∑ k, z H k = (hood H j).card :=
    by simp only [z,sum_boole,Nat.cast_id,hood]
  have tally := sum_congr (s₁:=univ) rfl fun k _ => each k
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,total] at tally
  omega

theorem change (f : ℕ → ℕ) :
    (∑ j, f (hood G j).card) + f R.d + f 0 + f (hood P a).card + f (hood P b).card =
    (∑ j, f (hood P j).card) + f (R.d+s+2-r) + f (r+2-s) +
      f ((hood P a).card + 1) + f ((hood P b).card + 1) := by
  have hs := L.hs
  have hr := L.hr
  have ha := L.mark s (.inl rfl)
  have hb := L.mark r (.inr rfl)
  have ia := L.away (show pos R a < R.d from (L.position (by omega : s < R.d)).trans_lt (by omega))
  have ib := L.away (show pos R b < R.d from (L.position hr).trans_lt hr)
  have av : a ≠ v := fun e => ia.2 ((congrArg Fin.val e).trans L.fresh)
  have bv : b ≠ v := fun e => ib.2 ((congrArg Fin.val e).trans L.fresh)
  have ab : a ≠ b := fun h => by
    have t := congrArg (pos R) h
    rw [L.position (by omega : s < R.d),L.position hr] at t
    omega
  have iv : i ≠ v := fun e => L.hi.ne ((congrArg Fin.val e).trans L.fresh)
  have empty : (hood P v).card = 0 := by
    have e (k) : P v k = false := (edge_sym _ _ _).trans (L.free k)
    simp [hood,e]
  have left : (hood G i).card = R.d+s+2-r := by have := L.far_card;omega
  have right : (hood G v).card = r+2-s := by have := L.near_card;omega
  have each (k : Vertex) :
      f (hood G k).card + (if k=i then f R.d else 0) + (if k=v then f 0 else 0) +
        (if k=a then f (hood P a).card else 0) + (if k=b then f (hood P b).card else 0) =
      f (hood P k).card + (if k=i then f (R.d+s+2-r) else 0) + (if k=v then f (r+2-s) else 0) +
        (if k=a then f ((hood P a).card+1) else 0) + (if k=b then f ((hood P b).card+1) else 0) := by
    by_cases ki : k=i
    · simp [ki,iv,ia.1.symm,ib.1.symm,left,oldDegree L,add_comm]
    by_cases kv : k=v
    · simp [kv,iv.symm,av.symm,bv.symm,right,empty,add_comm]
    by_cases ka : k=a
    · simp [ka,ia.1,av,ab,ha.2.2,add_comm]
    by_cases kb : k=b
    · simp [kb,ib.1,bv,ab.symm,hb.2.2,add_comm]
    simp [ki,kv,ka,kb,untouched L ki kv ka kb]
  have tally := sum_congr (s₁:=univ) rfl fun k _ => each k
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using tally

end T22.Split.LowRank
#print axioms T22.Split.LowRank.change
