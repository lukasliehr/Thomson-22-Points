import T22.RankMarkedBridge
import CAP.Core.PackedLinSound

/-! Compact homogeneous lifts for the order-two and order-three
marked tests. The smallest supported strides are checked for
injectivity. Omit the angular arithmetic only if at least one
of a root's two indexed edge features is identically zero. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Factory T22.Labelled.Kronecker Entry MvPolynomial Finset
open CAP.Wsos (Params sqSum nmon monoGo nth sqSum_exists spreadDot)
open CAP.Enum
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

def layout4 : Params := ⟨960,11,15,61,4,2,0,0,0,0,0,48,0,0,0⟩
def layout6 : Params := ⟨960,22,28,169,6,3,0,0,0,0,0,48,0,0,0⟩

def slim (g : Marked) := if g.degree ≤ 2 then layout4 else if g.degree ≤ 3 then layout6 else g.layout

theorem slim_sound (g : Marked) : Sound g.slim := by
  unfold slim
  split_ifs
  · exact ⟨CAP.Wsos.layoutInj_of_ok (by decide +kernel),by decide,by decide,by decide,by decide⟩
  · exact ⟨CAP.Wsos.layoutInj_of_ok (by decide +kernel),by decide,by decide,by decide,by decide⟩
  · exact g.sound

variable (g : Marked)

def clean (i j : Label) :=
  Nat.ble g.orders 6 && (Nat.ble g.degree 5 &&
    Nat.beq (CAP.slot (16*36) (g.rowIndex.getD i.val 0) j.val) 0)

theorem clean_ok {i j : Label} (h : g.clean i j = true) : g.nullIndex i j = true := by
  simp only [clean,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  apply (allBelow_iff _ _).mpr
  intro k hk
  apply (allBelow_iff _ _).mpr
  intro d hd
  have hk' : k < 6 := hk.trans_le h.1
  have hd' : d < 6 := by unfold count at hd; split_ifs at hd <;> omega
  apply Nat.beq_eq.mpr
  have hu := CAP.slot_row 16 36 (g.rowIndex.getD i.val 0) j.val (k*6+d) (by omega)
  rw [h.2.2] at hu
  simpa only [index,add_assoc] using hu.symm.trans (show CAP.slot 16 0 (k*6+d) = 0 by simp [CAP.slot])

def nilRoot (i j k : Label) := g.clean i j || g.clean i k

theorem nilRoot_ok {i j k : Label} (h : g.nilRoot i j k = true) : g.nullAt i j k = true :=
  Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp h).imp (g.clean_ok) (g.clean_ok))

def shortRoot (i j h : Label) (u v w x y : Entry) :=
  if g.nilRoot i j h then integer 0 else g.rooted i j h u v w x y

theorem shortRoot_eq (hb : g.empty = true) (ok : validStore g.rows = true) {P : Params}
    {i j h : Label} {u v w x y : Entry} {U V W : Poly}
    (hu : Models P u U) (hv : Models P v V) (hw : Models P w W)
    (hx : g.Good P i j x U) (hy : g.Good P i h y V) :
    Models P (g.shortRoot i j h u v w x y) (g.forms.rootPoly i j h U V W) := by
  unfold shortRoot
  split
  case isFalse => exact g.rooted_eq ok hu hv hw hx hy
  case isTrue h₀ =>
    apply Models.zero.congr
    symm
    simp only [Data.rootPoly,forms,root]
    apply sum_eq_zero
    intro p _
    rcases Bool.or_eq_true_iff.mp (g.nilRoot_ok h₀) with a|a
    · simp [feat_zero hb a p,plug]
    · simp [feat_zero hb a p,plug]

def sched4 : List (List ℕ) := [[0],
  [0,14400,10560,960],
  [0,14400,10560,960,28800,24960,21120,15360,11520,1920],
  [0,14400,10560,960,28800,24960,21120,15360,11520,1920,43200,39360,35520,31680,29760,25920,22080,16320,12480,2880],
  [0,14400,10560,960,28800,24960,21120,15360,11520,1920,43200,39360,35520,31680,29760,25920,22080,16320,12480,2880,57600,53760,49920,46080,42240,44160,40320,36480,32640,30720,26880,23040,17280,13440,3840],
  [0,14400,10560,960,28800,24960,21120,15360,11520,1920,43200,39360,35520,31680,29760,25920,22080,16320,12480,2880,57600,53760,49920,46080,42240,44160,40320,36480,32640,30720,26880,23040,17280,13440,3840,72000,68160,64320,60480,56640,52800,58560,54720,50880,47040,43200,45120,41280,37440,33600,31680,27840,24000,18240,14400,4800],
  [0],
  [0,10560,14400,960],
  [0,10560,14400,960,21120,24960,28800,11520,15360,1920],
  [0,10560,14400,960,21120,24960,28800,11520,15360,1920,31680,35520,39360,43200,22080,25920,29760,12480,16320,2880],
  [0,10560,14400,960,21120,24960,28800,11520,15360,1920,31680,35520,39360,43200,22080,25920,29760,12480,16320,2880,42240,46080,49920,53760,57600,32640,36480,40320,44160,23040,26880,30720,13440,17280,3840],
  [0,10560,14400,960,21120,24960,28800,11520,15360,1920,31680,35520,39360,43200,22080,25920,29760,12480,16320,2880,42240,46080,49920,53760,57600,32640,36480,40320,44160,23040,26880,30720,13440,17280,3840,52800,56640,60480,64320,68160,72000,43200,47040,50880,54720,58560,33600,37440,41280,45120,24000,27840,31680,14400,18240,4800],
  [0],
  [0,14400,960,10560],
  [0,14400,960,10560,28800,15360,1920,24960,11520,21120],
  [0,14400,960,10560,28800,15360,1920,24960,11520,21120,43200,29760,16320,2880,39360,25920,12480,35520,22080,31680],
  [0,14400,960,10560,28800,15360,1920,24960,11520,21120,43200,29760,16320,2880,39360,25920,12480,35520,22080,31680,57600,44160,30720,17280,3840,53760,40320,26880,13440,49920,36480,23040,46080,32640,42240],
  [0,14400,960,10560,28800,15360,1920,24960,11520,21120,43200,29760,16320,2880,39360,25920,12480,35520,22080,31680,57600,44160,30720,17280,3840,53760,40320,26880,13440,49920,36480,23040,46080,32640,42240,72000,58560,45120,31680,18240,4800,68160,54720,41280,27840,14400,64320,50880,37440,24000,60480,47040,33600,56640,43200,52800],
  [0],
  [0,960,14400,10560],
  [0,960,14400,10560,1920,15360,28800,11520,24960,21120],
  [0,960,14400,10560,1920,15360,28800,11520,24960,21120,2880,16320,29760,43200,12480,25920,39360,22080,35520,31680],
  [0,960,14400,10560,1920,15360,28800,11520,24960,21120,2880,16320,29760,43200,12480,25920,39360,22080,35520,31680,3840,17280,30720,44160,57600,13440,26880,40320,53760,23040,36480,49920,32640,46080,42240],
  [0,960,14400,10560,1920,15360,28800,11520,24960,21120,2880,16320,29760,43200,12480,25920,39360,22080,35520,31680,3840,17280,30720,44160,57600,13440,26880,40320,53760,23040,36480,49920,32640,46080,42240,4800,18240,31680,45120,58560,72000,14400,27840,41280,54720,68160,24000,37440,50880,64320,33600,47040,60480,43200,56640,52800],
  [0],
  [0,10560,960,14400],
  [0,10560,960,14400,21120,11520,1920,24960,15360,28800],
  [0,10560,960,14400,21120,11520,1920,24960,15360,28800,31680,22080,12480,2880,35520,25920,16320,39360,29760,43200],
  [0,10560,960,14400,21120,11520,1920,24960,15360,28800,31680,22080,12480,2880,35520,25920,16320,39360,29760,43200,42240,32640,23040,13440,3840,46080,36480,26880,17280,49920,40320,30720,53760,44160,57600],
  [0,10560,960,14400,21120,11520,1920,24960,15360,28800,31680,22080,12480,2880,35520,25920,16320,39360,29760,43200,42240,32640,23040,13440,3840,46080,36480,26880,17280,49920,40320,30720,53760,44160,57600,52800,43200,33600,24000,14400,4800,56640,47040,37440,27840,18240,60480,50880,41280,31680,64320,54720,45120,68160,58560,72000],
  [0],
  [0,960,10560,14400],
  [0,960,10560,14400,1920,11520,21120,15360,24960,28800],
  [0,960,10560,14400,1920,11520,21120,15360,24960,28800,2880,12480,22080,31680,16320,25920,35520,29760,39360,43200],
  [0,960,10560,14400,1920,11520,21120,15360,24960,28800,2880,12480,22080,31680,16320,25920,35520,29760,39360,43200,3840,13440,23040,32640,42240,17280,26880,36480,46080,30720,40320,49920,44160,53760,57600],
  [0,960,10560,14400,1920,11520,21120,15360,24960,28800,2880,12480,22080,31680,16320,25920,35520,29760,39360,43200,3840,13440,23040,32640,42240,17280,26880,36480,46080,30720,40320,49920,44160,53760,57600,4800,14400,24000,33600,43200,52800,18240,27840,37440,47040,56640,31680,41280,50880,60480,45120,54720,64320,58560,68160,72000]]

def sched6 : List (List ℕ) := [[0],
  [0,26880,21120,960],
  [0,26880,21120,960,53760,48000,42240,27840,22080,1920],
  [0,26880,21120,960,53760,48000,42240,27840,22080,1920,80640,74880,69120,63360,54720,48960,43200,28800,23040,2880],
  [0,26880,21120,960,53760,48000,42240,27840,22080,1920,80640,74880,69120,63360,54720,48960,43200,28800,23040,2880,107520,101760,96000,90240,84480,81600,75840,70080,64320,55680,49920,44160,29760,24000,3840],
  [0,26880,21120,960,53760,48000,42240,27840,22080,1920,80640,74880,69120,63360,54720,48960,43200,28800,23040,2880,107520,101760,96000,90240,84480,81600,75840,70080,64320,55680,49920,44160,29760,24000,3840,134400,128640,122880,117120,111360,105600,108480,102720,96960,91200,85440,82560,76800,71040,65280,56640,50880,45120,30720,24960,4800],
  [0],
  [0,21120,26880,960],
  [0,21120,26880,960,42240,48000,53760,22080,27840,1920],
  [0,21120,26880,960,42240,48000,53760,22080,27840,1920,63360,69120,74880,80640,43200,48960,54720,23040,28800,2880],
  [0,21120,26880,960,42240,48000,53760,22080,27840,1920,63360,69120,74880,80640,43200,48960,54720,23040,28800,2880,84480,90240,96000,101760,107520,64320,70080,75840,81600,44160,49920,55680,24000,29760,3840],
  [0,21120,26880,960,42240,48000,53760,22080,27840,1920,63360,69120,74880,80640,43200,48960,54720,23040,28800,2880,84480,90240,96000,101760,107520,64320,70080,75840,81600,44160,49920,55680,24000,29760,3840,105600,111360,117120,122880,128640,134400,85440,91200,96960,102720,108480,65280,71040,76800,82560,45120,50880,56640,24960,30720,4800],
  [0],
  [0,26880,960,21120],
  [0,26880,960,21120,53760,27840,1920,48000,22080,42240],
  [0,26880,960,21120,53760,27840,1920,48000,22080,42240,80640,54720,28800,2880,74880,48960,23040,69120,43200,63360],
  [0,26880,960,21120,53760,27840,1920,48000,22080,42240,80640,54720,28800,2880,74880,48960,23040,69120,43200,63360,107520,81600,55680,29760,3840,101760,75840,49920,24000,96000,70080,44160,90240,64320,84480],
  [0,26880,960,21120,53760,27840,1920,48000,22080,42240,80640,54720,28800,2880,74880,48960,23040,69120,43200,63360,107520,81600,55680,29760,3840,101760,75840,49920,24000,96000,70080,44160,90240,64320,84480,134400,108480,82560,56640,30720,4800,128640,102720,76800,50880,24960,122880,96960,71040,45120,117120,91200,65280,111360,85440,105600],
  [0],
  [0,960,26880,21120],
  [0,960,26880,21120,1920,27840,53760,22080,48000,42240],
  [0,960,26880,21120,1920,27840,53760,22080,48000,42240,2880,28800,54720,80640,23040,48960,74880,43200,69120,63360],
  [0,960,26880,21120,1920,27840,53760,22080,48000,42240,2880,28800,54720,80640,23040,48960,74880,43200,69120,63360,3840,29760,55680,81600,107520,24000,49920,75840,101760,44160,70080,96000,64320,90240,84480],
  [0,960,26880,21120,1920,27840,53760,22080,48000,42240,2880,28800,54720,80640,23040,48960,74880,43200,69120,63360,3840,29760,55680,81600,107520,24000,49920,75840,101760,44160,70080,96000,64320,90240,84480,4800,30720,56640,82560,108480,134400,24960,50880,76800,102720,128640,45120,71040,96960,122880,65280,91200,117120,85440,111360,105600],
  [0],
  [0,21120,960,26880],
  [0,21120,960,26880,42240,22080,1920,48000,27840,53760],
  [0,21120,960,26880,42240,22080,1920,48000,27840,53760,63360,43200,23040,2880,69120,48960,28800,74880,54720,80640],
  [0,21120,960,26880,42240,22080,1920,48000,27840,53760,63360,43200,23040,2880,69120,48960,28800,74880,54720,80640,84480,64320,44160,24000,3840,90240,70080,49920,29760,96000,75840,55680,101760,81600,107520],
  [0,21120,960,26880,42240,22080,1920,48000,27840,53760,63360,43200,23040,2880,69120,48960,28800,74880,54720,80640,84480,64320,44160,24000,3840,90240,70080,49920,29760,96000,75840,55680,101760,81600,107520,105600,85440,65280,45120,24960,4800,111360,91200,71040,50880,30720,117120,96960,76800,56640,122880,102720,82560,128640,108480,134400],
  [0],
  [0,960,21120,26880],
  [0,960,21120,26880,1920,22080,42240,27840,48000,53760],
  [0,960,21120,26880,1920,22080,42240,27840,48000,53760,2880,23040,43200,63360,28800,48960,69120,54720,74880,80640],
  [0,960,21120,26880,1920,22080,42240,27840,48000,53760,2880,23040,43200,63360,28800,48960,69120,54720,74880,80640,3840,24000,44160,64320,84480,29760,49920,70080,90240,55680,75840,96000,81600,101760,107520],
  [0,960,21120,26880,1920,22080,42240,27840,48000,53760,2880,23040,43200,63360,28800,48960,69120,54720,74880,80640,3840,24000,44160,64320,84480,29760,49920,70080,90240,55680,75840,96000,81600,101760,107520,4800,24960,45120,65280,85440,105600,30720,50880,71040,91200,111360,56640,76800,96960,117120,82560,102720,122880,108480,128640,134400]]
def c_delta (b : ℕ) := min g.slim.d (g.degree - (if b = 0 then 0 else if b = 7 then 2 else 1))
def c_schedule := if g.degree ≤ 2 then sched4 else if g.degree ≤ 3 then sched6 else g.schedule

def c_col (code b : ℕ) : ℕ → ℕ :=
  let w := pick g.blocks (8*(code/8)+b)
  let ps := g.c_schedule.getD (6*(code%8)+g.c_delta b) []
  fun i => spreadDot 48 (CAP.mask 48) ps (CAP.slot (48*nmon (g.c_delta b)) w i) 0

def c_monomials (b : ℕ) : ℕ :=
  let P := g.slim
  nth (monoGo P.W (P.W*P.k1) (P.W*P.k2) (P.d+1) 1 1 1) (g.c_delta b)

def c_sq (code b : ℕ) : Entry :=
  let m := g.c_monomials b
  let n := nmon (g.c_delta b)
  let z := n * 2^47
  ⟨4^34,g.c_delta b + g.c_delta b,n * (z*z),
    sqSum (CAP.mask 48 * m) (2^47*m) (g.c_col code b) n⟩

theorem c_sq_correct (code b : ℕ) :
    ∃ F : Poly, Models g.slim (g.c_sq code b) F ∧ ∀ x : Vector3, 0 ≤ eval x F :=
  have hd : g.c_delta b ≤ g.slim.d := min_le_left _ _
  have hδ : g.c_delta b ≤ g.slim.D := hd.trans (by unfold slim layout; split_ifs <;> decide)
  have hw : g.slim.w0 = 48 := by unfold slim layout; split_ifs <;> rfl
  have hlo : 1 ≤ g.slim.w0 := by rw [hw]; decide
  have hhi : g.slim.w0 ≤ g.slim.W := by unfold slim layout; split_ifs <;> decide
  have hk := g.slim_sound
  have ⟨G,hB,hV,hG⟩ := sqSum_exists g.slim hk.layout hk.first hk.second hk.size
    hlo hhi hδ (g.c_col code b) (nmon (g.c_delta b))
  have hm : g.c_monomials b = CAP.Wsos.monoN g.slim (g.c_delta b) :=
    CAP.Wsos.nth_monos g.slim (Nat.lt_succ_of_le hd)
  have he : CAP.Wsos.ev g.slim G = (g.c_sq code b).num :=
    by simpa only [c_sq,hm,hw] using! hV.symm
  have hs : liftZ G = C ((g.c_sq code b).den : ℝ) * (C (1/4^34:ℝ) * liftZ G) :=
    by rw [← mul_assoc,← C_mul]; norm_num [c_sq]
  ⟨C (1/4^34:ℝ) * liftZ G,⟨by norm_num [c_sq],G,by simpa only [hw] using! hB,he,hs⟩,
    fun x => (by simpa only [map_mul,eval_C] using!
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4^34) (hG ((eval x).comp liftZ))))⟩

def c_charge (code : ℕ) (d : Entry) : Entry :=
  sumF fun b : Fin 8 => (wt g.slim d (weight code b.val)).times (g.c_sq code b.val)

theorem c_charge_correct (code : ℕ) {d : Entry} {D : Poly} (h : Models g.slim d D) :
    ∃ F : Poly, Models g.slim (g.c_charge code d) F ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x D → 0 ≤ eval x F :=
  have ex : ∀ b : Fin 8, ∃ G : Poly, Models g.slim (g.c_sq code b.val) G ∧ ∀ x : Vector3, 0 ≤ eval x G :=
    fun b => g.c_sq_correct code b.val
  let G := fun b => (ex b).choose
  have hh (b : Fin 8) := (ex b).choose_spec
  ⟨∑ b : Fin 8, (weight code b.val).poly D * G b,
    Models.sumF (fun b : Fin 8 => (h.wt (weight code b.val)).times (hh b).1),
    fun x hx hd => (by rw [map_sum]
                       exact Finset.sum_nonneg fun b _ =>
                         (mul_nonneg (Weight.nonneg hx hd (weight code b.val)) ((hh b).2 x)).trans_eq
                         (map_mul (eval x) _ _).symm)⟩

theorem c_det_eq {u v w : Entry} {U V W : Poly}
    (hu : Models g.slim u U) (hv : Models g.slim v V) (hw : Models g.slim w W) :
    Models g.slim (Kronecker.det u v w) (determinant U V W) :=
  ((((Models.one.plus (((Models.two.times hu).times hv).times hw)).minus
    (hu.power 2)).minus (hv.power 2)).minus (hw.power 2))

def c_lhs (i j k : Label) (u v w : Entry) : Entry :=
  let x := variableAt g.slim 0
  let y := variableAt g.slim 1
  let z := variableAt g.slim 2
  (((g.sharesAt i j k x).plus (g.sharesAt i k j y)).plus (g.sharesAt j k i z)).minus
    ((integer 2).times (((g.shortRoot i j k u v w x y).plus
      (g.shortRoot j i k u w v x z)).plus (g.shortRoot k i j v w u y z)))


def c_debit (code : ℕ) (d : Entry) : Entry :=
  if code = 65535 then integer 0 else g.c_charge code d

theorem c_debit_correct (code : ℕ) {d : Entry} {D : Poly} (h : Models g.slim d D) :
    ∃ F : Poly, Models g.slim (g.c_debit code d) F ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x D → 0 ≤ eval x F :=
  if he : code = 65535 then by
    rw [c_debit,if_pos he]; exact ⟨0,Models.zero,fun _ _ _ => by simp⟩
  else by rw [c_debit,if_neg he]; exact g.c_charge_correct code h

def c_difference (i j k : Label) : Entry :=
  let u := product g.slim g.word i j 0
  let v := product g.slim g.word i k 1
  let w := product g.slim g.word j k 2
  (g.c_lhs i j k u v w).minus (g.c_debit (lookup g.squareIndex i j k.val) (Kronecker.det u v w))

theorem c_triangle_eq (hb : g.empty = true) (ok : validStore g.rows = true)
    {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k) :
    let u := (segment g.word i j).affine 0
    let v := (segment g.word i k).affine 1
    let w := (segment g.word j k).affine 2
    ∃ F : Poly, Models g.slim (g.c_difference i j k) (g.forms.triplePoly i j k u v w - F) ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x (determinant u v w) → 0 ≤ eval x F :=
  have hu := product_eq g.slim g.word i j 0
  have hv := product_eq g.slim g.word i k 1
  have hw := product_eq g.slim g.word j k 2
  have hx := g.at_axis g.slim h.1 0
  have hy := g.at_axis g.slim h.2.1 1
  have hz := g.at_axis g.slim h.2.2 2
  have hs := ((g.sharesAt_eq k hx).plus (g.sharesAt_eq j hy)).plus (g.sharesAt_eq i hz)
  have hr := ((g.shortRoot_eq hb ok hu hv hw hx hy).plus
     (g.shortRoot_eq hb ok hu hw hv (g.swap hx) hz)).plus
       (g.shortRoot_eq hb ok hv hw hu (g.swap hy) (g.swap hz))
  have ⟨F,hF,hpos⟩ := g.c_debit_correct (lookup g.squareIndex i j k.val) (c_det_eq g hu hv hw)
  ⟨F,(hs.minus (Models.two.times hr)).minus hF,hpos⟩

end T22.Labelled.Seal.Marked
