import T22.PriceSideData00
import T22.PriceSideData01
import T22.PriceSideData02
import T22.PriceSideData03
import T22.PriceSideData04
import T22.PriceSideData05
import T22.PriceSideData06
import T22.PriceSideData07
import T22.PriceSideData08
import T22.PriceSideRef
import T22.PriceSideGroups

/-! 160 fixed partial-moment recipes. Every pair domain, path, rounding
hint, automorphism and proposed aggregate budget is checked. Remaining
claims concern the factors, the coefficient residuals and their identity. -/
noncomputable section
namespace T22.Price.Wide
open Stages Moment.Marked
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def rows := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08

theorem accepted : Rows rows :=
  (both (both (both (both (both (both (both (both valid00 valid01) valid02) valid03) valid04) valid05) valid06) valid07) valid08)

theorem ordered : rows.map Prod.fst = remaining.map Prod.fst := by decide +kernel

def Comparisons : Prop :=
  ∀ i r, (i,r) ∈ remaining → ∀ w, (i,w) ∈ rows → ∀ c, ∀ hc : (i,c) ∈ codes,
    Code.Match r w (fun _ => True) (good hc)

def OrbitComparisons : Prop :=
  ∀ k : Fin 4, Code.Match (reference k) (vectors k) (First k) (good_ref k)

theorem required {α : Type} {xs : List (ℕ × α)} {i : ℕ} {r : Sums.Budget}
    (hs : xs.map Prod.fst = remaining.map Prod.fst) (hr : (i,r) ∈ remaining) :
    ∃ c, (i,c) ∈ xs :=
  have hi : i ∈ xs.map Prod.fst := hs.symm ▸ List.mem_map.mpr ⟨(i,r),hr,rfl⟩
  let ⟨(j,c),hc,e⟩ := List.mem_map.mp hi
  ⟨c,(show j = i from e) ▸ hc⟩

theorem moments (hp : Supports) (h : Comparisons) :
    ∀ i r, (i,r) ∈ remaining → Sums.Checked r (Census.weak.row i) (fun _ => True) :=
  fun i r hr =>
    let ⟨w,hw⟩ := required ordered hr
    let ⟨c,hc⟩ := required listed hr
    solved hp (Code.solve (h i r hr w hw c hc)) (fun _ _ => ordinary) (accepted i w hw)

theorem reference_cases (hp : Supports) (h : OrbitComparisons) :
    ∀ k, Sums.Checked (reference k) Census.refCode (First k) :=
  fun k => solved hp (Code.solve (h k)) (fun _ => prior) (orbit_guards k)

end T22.Price.Wide
