import T22.FaceCosts
import T22.FaceWheel
import CAP.Enum.ListSound

/-! A finite angular budget for any nine binary labels around a vertex.
Each of the two fees subtracted from a strong sector is charged to the
adjacent inserted sector. The income and outgo cancel exactly. -/
noncomputable section
open Real Finset
namespace T22.Drawing.Filter
variable {w : I → Bool}

def cost (w : I → Bool) (i : I) : ℕ :=
  if w i then
    if w (i-2) && w (i+2) then 14246 else 13606
  else if w (i+1) then 0
  else if w (i-1) || w (i+2) then 7347 else 6720

def legal (w : I → Bool) : Prop :=
  (∀ i, w i = true → w (i+1) = false) ∧ 3 ≤ ∑ i, (w i).toNat

instance (w : I → Bool) : Decidable (legal w) := by unfold legal;infer_instance

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem charge9 : ∀ a b c d e f g h i : Bool,
    let w := ![a,b,c,d,e,f,g,h,i]
    legal w → 62850 ≤ ∑ j, cost w j := by decide +kernel

theorem total_cost (hw : legal w) : 62850 ≤ ∑ i, cost w i :=
  have eq : w = ![w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8] :=
    funext fun i => by fin_cases i <;> rfl
  (show legal w → 62850 ≤ ∑ i, cost w i from Eq.mpr
    (congrArg (fun z => legal z → 62850 ≤ ∑ i, cost z i) eq)
    (charge9 _ _ _ _ _ _ _ _ _)) hw

def leftFee (w : I → Bool) (u : I → ℝ) (i : I) :=
  if w i && !w (i-2) then fee (u (i-1)) else 0

def rightFee (w : I → Bool) (u : I → ℝ) (i : I) :=
  if w i && !w (i+2) then fee (u (i+1)) else 0

def price (w : I → Bool) (u : I → ℝ) (i : I) :=
  ((cost w i:ℝ) / 10000) + leftFee w u i + rightFee w u i - rightFee w u (i-1) - leftFee w u (i+2)

def block (w : I → Bool) (θ : I → ℝ) (i : I) :=
  if w i then θ (i-1)+θ i else if w (i+1) then 0 else θ i

theorem total_price (w : I → Bool) (u : I → ℝ) :
    ∑ i, price w u i = (∑ i, (cost w i : ℝ))/10000 :=
  have h₁ : ∑ i, rightFee w u (i-1) = ∑ i, rightFee w u i := Equiv.sum_comp (Equiv.subRight 1) _
  have h₂ : ∑ i, leftFee w u (i+2) = ∑ i, leftFee w u i := Equiv.sum_comp (Equiv.addRight 2) _
  by simp only [price,sum_sub_distrib,sum_add_distrib,h₁,h₂,← sum_div]; ring

theorem total_block (hw : legal w) (θ : I → ℝ) : ∑ i, block w θ i = ∑ i, θ i :=
  let f := fun j => if w j then θ (j-1) else 0
  have e (i) : block w θ i = θ i + f i - f (i+1) :=
    if h : w i then by simp [block,f,h,hw.1 i h,add_comm]
    else by simp [block,f,h];split <;> simp
  have h₁ : ∑ i, f (i+1) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) _
  by simp only [e,sum_sub_distrib,sum_add_distrib,h₁,add_sub_cancel_right]

theorem infeasible (hw : legal w) (u θ : I → ℝ)
    (ht : ∑ i, θ i = 2*π) (hb : ∀ i, price w u i ≤ block w θ i) : False :=
  have h := sum_le_sum (s:=univ) (fun i _ => hb i)
  have b : (62850:ℝ) ≤ ∑ i, (cost w i:ℝ) := by exact_mod_cast total_cost hw
  by rw [total_price,total_block hw,ht] at h;linarith only [h,b,pi_lt_d4]

end T22.Drawing.Filter
