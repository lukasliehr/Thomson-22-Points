import T22.FullData
import T22.FullCheck
import T22.FaceStrong
import T22.LocalStrongDomain

/-! Exact transfer from 63 sieve graphs to the last 62 graphs.
The exceptional comparison is made in its original labels. -/
namespace T22.Census
open CAP.Enum

def routeAt (i : ℕ) : ℕ := Filter.tagAt soloTag i

noncomputable def routes (i : ℕ) : Bool :=
  let j := routeAt i
  if Nat.beq i 47 then Nat.beq j 0 else
    Nat.blt 0 j && Nat.ble j strong.size && Nat.beq (sieve.row i) (strong.row (j-1))

theorem destinations : allBelow routes sieve.size = true := by decide +kernel

def Row47 := ∀ Y, State Y (sieve.row 47) → Price.Compatible Y (sieve.row 47) →
  Full Y (sieve.row 47) → Packed.Bern.Nonedges Y (sieve.row 47) → ceiling < energy Y

theorem last_strong (w : Row47) {Y : Config} {q : ℕ} (s : State Y q)
    (c : Price.Compatible Y q) (f : Full Y q) (n : Packed.Bern.Nonedges Y q)
    (h : sieve.has q) : strong.has q :=
  let ⟨i,hi,e⟩ := h
  if eq : i = 47 then
    have hq : sieve.row 47 = q := eq ▸ e
    False.elim ((w Y (hq.symm ▸ s) (hq.symm ▸ c) (hq.symm ▸ f) (hq.symm ▸ n)).not_ge s.bound)
  else
    have hm := (allBelow_iff _ _).mp destinations i hi
    have hp : 0 < routeAt i ∧ routeAt i ≤ strong.size ∧ sieve.row i = strong.row (routeAt i-1) :=
      by simpa only [routes,Nat.beq_eq,if_neg eq,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] using hm
    ⟨routeAt i-1,by omega,hp.2.2.symm.trans e⟩
end T22.Census
