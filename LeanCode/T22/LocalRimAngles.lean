import T22.LocalRimQuad
import T22.LocalWeakAccurate
import T22.MomentWeakFit

namespace T22.Labelled.Seal.Marked
noncomputable section
open Moment Moment.Marked
open scoped RealInnerProductSpace

def mix (m : ℕ) (a b : ℝ) :=
  if m=0 then a else if 4 ≤ m then b else (↑(4-m:ℕ):ℝ)/4*a + (m:ℝ)/4*b

theorem mix_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) (m : ℕ) : mix m a b ≤ c := by
  unfold mix
  split_ifs with h k
  · exact ha
  · exact hb
  · interval_cases m <;> norm_num <;> linarith only [ha,hb]

theorem mix_same (m : ℕ) (a : ℝ) : mix m a a = a := by
  unfold mix
  split_ifs with h k
  · rfl
  · rfl
  · interval_cases m <;> norm_num <;> ring

def place (x y z : ℝ) : Spot :=
  if x < 0.475 then .weak else if y < 0.475 then .left else if z < 0.475 then .right else .full

def estimate (p : Bool) (m : ℕ) (x y z : ℝ) :=
  mix m (Moment.Marked.lower p false x y z) (Moment.Marked.lower p true x y z)

theorem supports : Supports := Theta.Inserted.supports Weak.Model.accurate

variable {Y : Config} {q w : ℕ} {i j k : Label}
theorem estimate_le (s : Setup Y q w) (p : Bool) (m : ℕ) (hf : Strong.face q i j k = true) :
    estimate p m ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ≤ Theta.sign p * Strong.corner Y i j k :=
  mix_le (lower_valid s supports p false hf) (lower_valid s supports p true hf) m

theorem cap_le (s : Setup Y q w) (p : Bool) (m : ℕ) (hf : Strong.face q i j k = true) :
    estimate p m ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ - 2*Theta.cap p/Rank.degree q k ≤
      Theta.sign p * (Strong.corner Y i j k - 2*Real.pi/Rank.degree q k) := by
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Theta.cap_le p)
    (show (0:ℝ) ≤ 2 by norm_num)) (Nat.cast_nonneg (α:=ℝ) (Rank.degree q k))
  rw [mul_sub,←mul_div_assoc,mul_left_comm (Theta.sign p) 2]
  linarith only [estimate_le s p m hf,h]

theorem weak_price (s : Setup Y q w) (m : ℕ) (hf : Strong.face q i j k = true)
    (hw : ⟪Y i,Y j⟫ < 0.475) :
    let x := ⟪Y i,Y j⟫
    let y := ⟪Y i,Y k⟫
    let z := ⟪Y j,Y k⟫
    estimate true m x y z + Theta.incident false x y z + Theta.incident false x z y ≤
      -Price.Chart.excess (Y i) (Y j) (Y k) :=
  have b := Rim.side s.s s.c.gaps hf hw
  have ha := estimate_le s true m hf
  have hb := (supports.2 false _ _ _ b.ab b.ac b.bc).2
  have hc := (supports.2 false _ _ _ b.ab b.bc b.ac).2
  by simp only [Price.Chart.excess,Price.Chart.turn,Strong.corner,Theta.sign,
       Bool.false_eq_true,if_false,if_true] at ha hb hc ⊢
     linarith only [ha,hb,hc]

namespace Code
variable (u : Vector3)
theorem v_raw (x y z : Code) : ∀ t, (raw t x y z).atV u =
    Theta.value t (x.atV u) (y.atV u) (z.atV u)
  | [] => by simp [raw,Theta.value]
  | a::t => by
    rw [raw,v_add,v_mul,v_mul,v_mul,v_cheb,v_cheb,v_cheb,
      v_pos u _ (by decide : 0 < 2^30),v_raw x y z t]
    simp only [Theta.value,Theta.Term.value,Nat.cast_pow,Nat.cast_ofNat,List.map_cons,
      List.sum_cons,div_mul_eq_mul_div]

theorem v_average (m : ℕ) (a b : Code) :
    (average m a b).atV u = mix m (a.atV u) (b.atV u) := by
  unfold average mix
  split_ifs <;> simp

theorem v_contact (p : Bool) (x y z : Code) :
    (contact p x y z).atV u = Theta.contact p (x.atV u) (y.atV u) (z.atV u) := by
  rw [contact,v_raw,v_strong,v_strong,v_strong]; rfl

theorem v_opposite (p : Bool) (x y z : Code) :
    (opposite p x y z).atV u = Theta.opposite p (x.atV u) (y.atV u) (z.atV u) := by
  rw [opposite,v_raw,v_inserted,v_adjacent,v_adjacent]; rfl

theorem v_incident (p : Bool) (x y z : Code) :
    (incident p x y z).atV u = Theta.incident p (x.atV u) (y.atV u) (z.atV u) := by
  rw [incident,v_raw,v_inserted,v_adjacent,v_adjacent]; rfl

theorem v_angle (p : Bool) (m : ℕ) (x y z : Code) :
    (angle p m (place (x.atV u) (y.atV u) (z.atV u)) x y z).atV u =
      estimate p m (x.atV u) (y.atV u) (z.atV u) := by
  unfold estimate Moment.Marked.lower place
  simp only [Bool.false_eq_true,if_false,if_true]
  split_ifs <;> simp only [angle,v_average,v_contact,v_incident,v_opposite,mix_same,
    Solid.entryPrice,Bool.false_eq_true,if_false,if_true]

theorem v_cap (p : Bool) {d : ℕ} (hd : 0 < d) :
    (angleCap p d).atV u = 2*Theta.cap p/d := by
  rw [angleCap,v_pos u _ (show 0 < 10^15*d by positivity)]
  cases p <;> norm_num [Theta.cap,div_mul_eq_div_div]

end Code
end
end T22.Labelled.Seal.Marked
