import T22.FaceMarkedQuick
import T22.RefSignedQuick

/-! Bilinear evaluation at a repeated root has just one power of the
normalized variable. The angular recurrence also has a closed form. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Swift
open Quick (sumN total_nonempty)

def mono (f : ℕ → ℕ → ℤ) (n : ℕ) : Entry :=
  ⟨4^39,2*n,
    sumN (fun d => sumN (fun e => (f d e).natAbs) (n+1)) (n+1),
    Digits.total (fun d => Digits.total (fun e => f d e * 2^(3000*(d+e))) (n+1)) (n+1)⟩

theorem simple (u : ℤ) (d e : ℕ) :
    ((rat u (4^39)).times (X₀.power d)).times (X₀.power e) =
      ⟨4^39,d+e,u.natAbs,u * 2^(3000*(d+e))⟩ :=
  by simp only [X₀,rat,times,power,variableAt,
       show CAP.Wsos.kpt pairLayout 0 = 2^3000 from rfl,
       one_pow,mul_one,one_mul,zero_add,← pow_mul,mul_add,pow_add,mul_assoc]

theorem mono_eq (f : ℕ → ℕ → ℤ) (n : ℕ) :
    total (fun d => total (fun e =>
      ((rat (f d e) (4^39)).times (X₀.power d)).times (X₀.power e)) (n+1)) (n+1) = mono f n :=
  have hd : 0 < (4:ℕ)^39 := by decide
  have e (d) := total_nonempty (f := fun e => ((rat (f d e) (4^39)).times
    (X₀.power d)).times (X₀.power e)) hd (fun e => simple (f d e) d e) n
  by unfold mono
     rw [two_mul]
     exact total_nonempty (s := n) hd (fun d => by rw [e d,Nat.add_comm d n]) n

variable (g : Marked)

def quad (i j : Label) (k : ℕ) :=
  if k ≤ g.degree then mono (g.gramTerm i j j k) (g.degree-k) else integer 0

theorem quad_eq {i j : Label} (h : i ≠ j) (k : ℕ) :
    quad g i j k = g.bilinear i j j k X₀ X₀ := by
  unfold quad bilinear count
  simp only [if_neg h]
  split
  · rename_i u
    rw [Nat.succ_sub u]
    exact (mono_eq _ _).symm
  · rw [Nat.sub_eq_zero_of_le (by omega : g.degree+1 ≤ k)]
    rfl

theorem diag_circle (u : Poly) : ∀ k, circle u u 1 k = (1-u^2)^k
  | 0 => by simp [circle]
  | 1 => by simp [circle,pow_two]
  | k+2 => by
    rw [circle,diag_circle u (k+1),diag_circle u k,pow_succ,pow_succ]
    ring

def square (i j : Label) (p : Entry) :=
  total (fun k => (quad g i j k).times (((integer 1).minus (p.power 2)).power k)) g.orders

theorem square_eq (ok : validStore g.rows = true)
    {i j : Label} (h : i ≠ j) {x : Entry} {u : Poly}
    (hp : Models pairLayout x u) (hx : g.Good pairLayout i j X₀ u) :
    Models pairLayout (square g i j x) (g.forms.rootPoly i j j u u 1) :=
  let t := fun k => (∑ r : Fin 106, plug (g.feat i j k r) u *
      plug (g.feat i j k r) u) * (1-u^2)^k
  (Models.total (q := t) g.orders fun k _ => by
    rw [quad_eq _ h]
    exact (g.bilinear_eq ok k hx hx).times ((Models.one.minus (hp.power 2)).power k)).congr
    ((Fin.sum_univ_eq_sum_range t g.orders).symm.trans
      (by unfold Data.rootPoly forms root
          simp [Matrix.one_apply,t,diag_circle]))

theorem first_only (i j : Label) (u : Poly) (ho : 0 < g.orders) :
    g.forms.rootPoly i i j 1 u u =
      ∑ r : Fin 106, plug (g.feat i i 0 r) 1 * plug (g.feat i j 0 r) u := by
  unfold Data.rootPoly forms root
  simp only [Matrix.one_apply]
  rw [sum_eq_single (⟨0,ho⟩ : Fin g.orders)]
  · simp [circle]
  · intro k _ hk
    have hk' : k.val ≠ 0 := fun e => hk (Fin.ext e)
    simp [feat,count,hk',plug]
  simp

theorem second_only (i j : Label) (u : Poly) (ho : 0 < g.orders) :
    g.forms.rootPoly i j i u 1 u =
      ∑ r : Fin 106, plug (g.feat i i 0 r) 1 * plug (g.feat i j 0 r) u := by
  unfold Data.rootPoly forms root
  simp only [Matrix.one_apply]
  rw [sum_eq_single (⟨0,ho⟩ : Fin g.orders)]
  · simp [circle,mul_comm]
  · intro k _ hk
    have hk' : k.val ≠ 0 := fun e => hk (Fin.ext e)
    simp [feat,count,hk',plug]
  simp

end Swift
end T22.Labelled.Seal.Marked
