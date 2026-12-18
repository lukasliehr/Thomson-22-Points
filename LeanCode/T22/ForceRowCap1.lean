import T22.ForceProjection
import T22.ForceMix
import T22.ForceCap1

open Real

open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


namespace RowCap1

def coefficient : ℕ → ℕ → ℝ
  | 1,0 => (-1165428074978391/1000000000000000)
  | 2,0 => (-7378619329238191/10000000000000000)
  | 2,2 => (22877186894105447/100000000000000000)
  | 3,0 => (-20727474787910463/50000000000000000)
  | 3,2 => (7938748307226509/50000000000000000)
  | 4,0 => (-3845206644588291/20000000000000000)
  | 4,2 => (71500279002809/781250000000000)
  | 4,4 => (348778701883897/20000000000000000)
  | 5,0 => (-3041603477938263/50000000000000000)
  | 5,2 => (425311964114217/10000000000000000)
  | 5,4 => (9455320312250787/1000000000000000000)
  | 6,0 => (-408870891973841/200000000000000000)
  | 6,2 => (7270726449871441/500000000000000000)
  | 6,4 => (277974885411313/62500000000000000)
  | 6,6 => (876360457244739/1000000000000000000)
  | 7,0 => (1613360650406239/200000000000000000)
  | 7,2 => (155851840703463/62500000000000000)
  | 7,4 => (645022074481643/500000000000000000)
  | 7,6 => (392844336729063/1000000000000000000)
  | 8,0 => (1074971040374507/500000000000000000)
  | 8,2 => (-30385238450363/200000000000000000)
  | 8,4 => (59401729471451/500000000000000000)
  | 8,6 => (31543503453823/500000000000000000)
  | 8,8 => (2079126023297/200000000000000000)
  | _, _ => 0

def weight (n m : ℕ) (t : ℝ) :=
  coefficient n m * (Real.sqrt ((1+t)/2))^n * (Real.sqrt ((1-t)/2))^m

def support : Support :=
  ((((order1 (6564458231911/10000000000000) (by norm_num) (weight 1)).add
      (order2 (2283147095053/5000000000000) (by norm_num) (weight 2))).add
      ((order3 (2924014089747/10000000000000) (by norm_num) (weight 3)).add
      (order4 (1677829631493/10000000000000) (by norm_num) (weight 4)))).add
      (((order5 (205942149453/2500000000000) (by norm_num) (weight 5)).add
      (order6 (315294846249/10000000000000) (by norm_num) (weight 6))).add
      ((order7 (75980416349/10000000000000) (by norm_num) (weight 7)).add
      (order8 (4001645501/10000000000000) (by norm_num) (weight 8)))))

theorem kernel_eq (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    support.kernel x y = cap1 ⟪x,y⟫ - (4410751090251/5000000000000) := by
  simp only [support, kernel_add, order1_eq _ _ _ hx hy, order2_eq _ _ _ hx hy, order3_eq _ _ _ hx hy, order4_eq _ _ _ hx hy, order5_eq _ _ _ hx hy, order6_eq _ _ _ hx hy, order7_eq _ _ _ hx hy, order8_eq _ _ _ hx hy, cap1]
  ring

def witness : AnchorWitness := induced support (4412751013369/10000000000000) (4410751090251/5000000000000) (cap1 1)

theorem completion {l h : ℝ} (hl : -1 < l) (hh : h < 1) : witness.completion l h :=
  complete support cap1 (4410751090251/5000000000000) (4412751013369/10000000000000) hl hh
    (fun _ hy i j hij => by
      simpa only [gram, add_zero, ← chord hy] using cap1.bound _ (chord_pos hy hij) (chord_upper hy i j))
    kernel_eq

def modeSum (t r s : ℝ) :=
    (-1165428074978391/4000000000000000) * mode1m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-7378619329238191/320000000000000000) * mode2m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (22877186894105447/3200000000000000000) * mode2m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-20727474787910463/6400000000000000000) * mode3m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (7938748307226509/6400000000000000000) * mode3m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-3845206644588291/40960000000000000000) * mode4m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (71500279002809/800000000000000000) * mode4m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (348778701883897/20480000000000000000) * mode4m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-3041603477938263/409600000000000000000) * mode5m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (425311964114217/40960000000000000000) * mode5m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (9455320312250787/4096000000000000000000) * mode5m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-408870891973841/13107200000000000000000) * mode6m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (7270726449871441/32768000000000000000000) * mode6m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (277974885411313/2048000000000000000000) * mode6m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (876360457244739/32768000000000000000000) * mode6m6 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1613360650406239/52428800000000000000000) * mode7m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (155851840703463/16384000000000000000000) * mode7m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (645022074481643/65536000000000000000000) * mode7m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (392844336729063/131072000000000000000000) * mode7m6 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1074971040374507/4194304000000000000000000) * mode8m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-30385238450363/419430400000000000000000) * mode8m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (59401729471451/1048576000000000000000000) * mode8m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (31543503453823/524288000000000000000000) * mode8m6 (axisA r s) (axisB r s) (1+t) (1-t) +
    (2079126023297/209715200000000000000000) * mode8m8 (axisA r s) (axisB r s) (1+t) (1-t)

def charge (t : ℝ) :=
    (1358222597947838154455116948881/1312891646382200000000000000000) * ((1+t)/2)^1 * ((1-t)/2)^0 +
    (54444023205807451674244412952481/91325883802120000000000000000000) * ((1+t)/2)^2 * ((1-t)/2)^0 +
    (1570097040563490086066503065209427/2283147095053000000000000000000000) * ((1+t)/2)^2 * ((1-t)/2)^2 +
    (143209403694487964374607234958123/487335681624500000000000000000000) * ((1+t)/2)^3 * ((1-t)/2)^0 +
    (63023724685491762129591832327081/24366784081225000000000000000000) * ((1+t)/2)^3 * ((1-t)/2)^2 +
    (4928538046528647886652298100227/44742123506480000000000000000000) * ((1+t)/2)^4 * ((1-t)/2)^0 +
    (15336869692438588702289671443/3413553123968505859375000000) * ((1+t)/2)^4 * ((1-t)/2)^2 +
    (2554578240644142231474226038789/139819135957750000000000000000) * ((1+t)/2)^4 * ((1-t)/2)^4 +
    (3083783905668712512053746485723/137294766302000000000000000000000) * ((1+t)/2)^5 * ((1-t)/2)^0 +
    (1266231867730851064381950661623/274589532604000000000000000000) * ((1+t)/2)^5 * ((1-t)/2)^2 +
    (16897182537172578512930222620560741/171618457877500000000000000000000) * ((1+t)/2)^5 * ((1-t)/2)^4 +
    (167175406303484356673028293281/2522358769992000000000000000000000) * ((1+t)/2)^6 * ((1-t)/2)^0 +
    (370044241762021174996517991915367/131372852603750000000000000000000) * ((1+t)/2)^6 * ((1-t)/2)^2 +
    (14604036977772760061348604570141/51317520548339843750000000000) * ((1+t)/2)^6 * ((1-t)/2)^4 +
    (4790063719425511376029087401940677/1642160657546875000000000000000) * ((1+t)/2)^6 * ((1-t)/2)^6 +
    (2602932588279242534355730125121/607843330792000000000000000000000) * ((1+t)/2)^7 * ((1-t)/2)^0 +
    (4590771491374287598014336357741/7419962534082031250000000000000) * ((1+t)/2)^7 * ((1-t)/2)^2 +
    (37607616425483651921263144924977/103234261343750000000000000000) * ((1+t)/2)^7 * ((1-t)/2)^4 +
    (37538882896238400820969958618953467/1187194005453125000000000000000) * ((1+t)/2)^7 * ((1-t)/2)^6 +
    (1155562737643849958694815493049/200082275050000000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^0 +
    (8309364441168762770533485921/114332728600000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^2 +
    (3143951828601710217143224452291/17864488843750000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^4 +
    (242024987468610824241839700571947/2233061105468750000000000000) * ((1+t)/2)^8 * ((1-t)/2)^6 +
    (3154446995827458626235843263361/2233061105468750000000000) * ((1+t)/2)^8 * ((1-t)/2)^8

theorem linear_eq (t r s : ℝ) (hl : -1 < t) (hu : t < 1) :
    witness.lin t r s = modeSum t r s := by
  simp only [witness, induced, support, order1, order2, order3, order4, order5, order6, order7, order8, linear_add, linear_atom,
    weight, coefficient, zero_mul, zero_add, add_zero, mode1m0_eq _ t r s hl hu,
    mode2m0_eq _ t r s hl hu,
    mode2m2_eq _ t r s hl hu,
    mode3m0_eq _ t r s hl hu,
    mode3m2_eq _ t r s hl hu,
    mode4m0_eq _ t r s hl hu,
    mode4m2_eq _ t r s hl hu,
    mode4m4_eq _ t r s hl hu,
    mode5m0_eq _ t r s hl hu,
    mode5m2_eq _ t r s hl hu,
    mode5m4_eq _ t r s hl hu,
    mode6m0_eq _ t r s hl hu,
    mode6m2_eq _ t r s hl hu,
    mode6m4_eq _ t r s hl hu,
    mode6m6_eq _ t r s hl hu,
    mode7m0_eq _ t r s hl hu,
    mode7m2_eq _ t r s hl hu,
    mode7m4_eq _ t r s hl hu,
    mode7m6_eq _ t r s hl hu,
    mode8m0_eq _ t r s hl hu,
    mode8m2_eq _ t r s hl hu,
    mode8m4_eq _ t r s hl hu,
    mode8m6_eq _ t r s hl hu,
    mode8m8_eq _ t r s hl hu, modeSum]
  ring

theorem cost_eq (t : ℝ) (hl : -1 < t) (hu : t < 1) :
    support.cost t = charge t := by
  simp only [support, order1, order2, order3, order4, order5, order6, order7, order8, cost_add, cost_atom,
    weight, coefficient, zero_mul, square_weight _ _ _ t hl hu, charge]
  generalize (1+t)/2 = u, (1-t)/2 = v
  ring

theorem base_eq (t : ℝ) (hl : -1 < t) (hu : t < 1) :
    witness.base t = 190*(4410751090251/5000000000000) - 20/2*(1059477603073/625000000000) - charge t := by
  simp only [witness,induced,cost_eq t hl hu,cap1,Rank.Zonal.P_one]
  ring

theorem ready {l h : ℝ} (hl : -1 < l) (hh : h < 1) : Ready witness l h :=
  ⟨completion hl hh, by norm_num [witness,induced], fun t ht r s =>
    have ha : axisA s r = axisA r s := by rw [axisA, axisA, add_comm]
    have hb : azX (axisB s r) (1+t) = azX (axisB r s) (1+t) :=
      by simp only [axisB, azX, mul_pow, sub_sq_comm s r]
    by simp only [linear_eq t r s (hl.trans_le ht.1) (ht.2.trans_lt hh),
         linear_eq t s r (hl.trans_le ht.1) (ht.2.trans_lt hh),
         modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode7m0, mode7m2, mode7m4, mode7m6, mode8m0, mode8m2, mode8m4, mode8m6, mode8m8, ha, hb]⟩

end RowCap1
end T22.Force
