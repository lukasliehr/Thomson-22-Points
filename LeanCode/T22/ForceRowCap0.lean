import T22.ForceProjection
import T22.ForceMix
import T22.ForceCap0

open Real

open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


namespace RowCap0

def coefficient : ℕ → ℕ → ℝ
  | 1,0 => (-3083424893246039/2500000000000000)
  | 2,0 => (-3986800911900901/5000000000000000)
  | 2,2 => (1614716003693113/1000000000000000000)
  | 3,0 => (-224218316087449/500000000000000)
  | 3,2 => (1435599467299257/250000000000000000)
  | 4,0 => (-1013295414736319/5000000000000000)
  | 4,2 => (4961939310185909/1000000000000000000)
  | 4,4 => (8556186003767/1562500000000000)
  | 5,0 => (-29806013020055377/500000000000000000)
  | 5,2 => (1471742481485203/500000000000000000)
  | 5,4 => (1352760119673873/500000000000000000)
  | 6,0 => (1355653769113147/1000000000000000000)
  | 6,2 => (794395566706601/500000000000000000)
  | 6,4 => (1361280975550749/1000000000000000000)
  | 6,6 => (11458900958123/50000000000000000)
  | 7,0 => (1171102639325751/125000000000000000)
  | 7,2 => (262742064664113/1000000000000000000)
  | 7,4 => (422213229013129/1000000000000000000)
  | 7,6 => (56272097702873/500000000000000000)
  | 8,0 => (1426197753595189/1000000000000000000)
  | 8,2 => (5494736507509/200000000000000000)
  | 8,4 => (34534814316999/1000000000000000000)
  | 8,6 => (17577520019273/1000000000000000000)
  | 8,8 => (2008494458661/1000000000000000000)
  | _, _ => 0

def weight (n m : ℕ) (t : ℝ) :=
  coefficient n m * (Real.sqrt ((1+t)/2))^n * (Real.sqrt ((1-t)/2))^m

def support : Support :=
  ((((order1 (6549986284909/10000000000000) (by norm_num) (weight 1)).add
      (order2 (2273242017401/5000000000000) (by norm_num) (weight 2))).add
      ((order3 (2901881566141/10000000000000) (by norm_num) (weight 3)).add
      (order4 (414043875679/2500000000000) (by norm_num) (weight 4)))).add
      (((order5 (804887009251/10000000000000) (by norm_num) (weight 5)).add
      (order6 (75344856127/2500000000000) (by norm_num) (weight 6))).add
      ((order7 (68234350351/10000000000000) (by norm_num) (weight 7)).add
      (order8 (7348749/39062500000) (by norm_num) (weight 8)))))

theorem kernel_eq (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    support.kernel x y = cap0 ⟪x,y⟫ - (1763208784043/2000000000000) := by
  simp only [support, kernel_add, order1_eq _ _ _ hx hy, order2_eq _ _ _ hx hy, order3_eq _ _ _ hx hy, order4_eq _ _ _ hx hy, order5_eq _ _ _ hx hy, order6_eq _ _ _ hx hy, order7_eq _ _ _ hx hy, order8_eq _ _ _ hx hy, cap0]
  ring

def witness : AnchorWitness := induced support (2460976411153/10000000000000) (1763208784043/2000000000000) (cap0 1)

theorem completion {l h : ℝ} (hl : -1 < l) (hh : h < 1) : witness.completion l h :=
  complete support cap0 (1763208784043/2000000000000) (2460976411153/10000000000000) hl hh
    (fun _ hy i j hij => by
      simpa only [gram, add_zero, ← chord hy] using cap0.bound _ (chord_pos hy hij) (chord_upper hy i j))
    kernel_eq

def modeSum (t r s : ℝ) :=
    (-3083424893246039/10000000000000000) * mode1m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-3986800911900901/160000000000000000) * mode2m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1614716003693113/32000000000000000000) * mode2m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-224218316087449/64000000000000000) * mode3m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1435599467299257/32000000000000000000) * mode3m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-1013295414736319/10240000000000000000) * mode4m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (4961939310185909/1024000000000000000000) * mode4m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (8556186003767/1600000000000000000) * mode4m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (-29806013020055377/4096000000000000000000) * mode5m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1471742481485203/2048000000000000000000) * mode5m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1352760119673873/2048000000000000000000) * mode5m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1355653769113147/65536000000000000000000) * mode6m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (794395566706601/32768000000000000000000) * mode6m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1361280975550749/32768000000000000000000) * mode6m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (11458900958123/1638400000000000000000) * mode6m6 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1171102639325751/32768000000000000000000) * mode7m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (262742064664113/262144000000000000000000) * mode7m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (422213229013129/131072000000000000000000) * mode7m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (56272097702873/65536000000000000000000) * mode7m6 (axisA r s) (axisB r s) (1+t) (1-t) +
    (1426197753595189/8388608000000000000000000) * mode8m0 (axisA r s) (axisB r s) (1+t) (1-t) +
    (5494736507509/419430400000000000000000) * mode8m2 (axisA r s) (axisB r s) (1+t) (1-t) +
    (34534814316999/2097152000000000000000000) * mode8m4 (axisA r s) (axisB r s) (1+t) (1-t) +
    (17577520019273/1048576000000000000000000) * mode8m6 (axisA r s) (axisB r s) (1+t) (1-t) +
    (2008494458661/1048576000000000000000000) * mode8m8 (axisA r s) (axisB r s) (1+t) (1-t)

def charge (t : ℝ) :=
    (9507509072289347003558189189521/8187482856136250000000000000000) * ((1+t)/2)^1 * ((1-t)/2)^0 +
    (15894581511133855776853244611801/22732420174010000000000000000000) * ((1+t)/2)^2 * ((1-t)/2)^0 +
    (7821923317747971946365250892307/227324201740100000000000000000000000) * ((1+t)/2)^2 * ((1-t)/2)^2 +
    (50273853269091191039415327601/145094078307050000000000000000) * ((1+t)/2)^3 * ((1-t)/2)^0 +
    (6182837491529731405444778256147/1813675978838125000000000000000000) * ((1+t)/2)^3 * ((1-t)/2)^2 +
    (1026767597525648728424297669761/8280877513580000000000000000000) * ((1+t)/2)^4 * ((1-t)/2)^0 +
    (221587575461713930053601279406529/16561755027160000000000000000000000) * ((1+t)/2)^4 * ((1-t)/2)^2 +
    (658874870379524748043712601/361017609234619140625000000) * ((1+t)/2)^4 * ((1-t)/2)^4 +
    (888398412151710655566020146612129/40244350462550000000000000000000000) * ((1+t)/2)^5 * ((1-t)/2)^0 +
    (45486544567972685000306866975389/2012217523127500000000000000000000) * ((1+t)/2)^5 * ((1-t)/2)^2 +
    (1037587286762500370851263291013143/125763595195468750000000000000000) * ((1+t)/2)^5 * ((1-t)/2)^4 +
    (1837797141710681675014888243609/60275884901600000000000000000000000) * ((1+t)/2)^6 * ((1-t)/2)^0 +
    (13252350644465136942393956437221/376724280635000000000000000000000) * ((1+t)/2)^6 * ((1-t)/2)^2 +
    (1050699702122758174431096819387567/37672428063500000000000000000000) * ((1+t)/2)^6 * ((1-t)/2)^4 +
    (2456874259365799072655471026719/11772633769843750000000000000) * ((1+t)/2)^6 * ((1-t)/2)^6 +
    (1371481391835740032619891714001/213232344846875000000000000000000) * ((1+t)/2)^7 * ((1-t)/2)^0 +
    (13047311190808617119367404509341/1705858758775000000000000000000000) * ((1+t)/2)^7 * ((1-t)/2)^2 +
    (370610878356927572295921836562639/8529293793875000000000000000000) * ((1+t)/2)^7 * ((1-t)/2)^4 +
    (770240873513360646901870719700347/266540431058593750000000000000) * ((1+t)/2)^7 * ((1-t)/2)^6 +
    (2034040032359963438174883945721/376255948800000000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^0 +
    (634034715025996259081086701/125418649600000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^2 +
    (2479526418412056543162700916079/78386656000000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^4 +
    (175360727627929573657178567258943/9798332000000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^6 +
    (6868780952826568563677768499621/61239575000000000000000000) * ((1+t)/2)^8 * ((1-t)/2)^8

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
    witness.base t = 190*(1763208784043/2000000000000) - 20/2*(8415454726211/5000000000000) - charge t := by
  simp only [witness,induced,cost_eq t hl hu,cap0,Rank.Zonal.P_one]
  ring

theorem ready {l h : ℝ} (hl : -1 < l) (hh : h < 1) : Ready witness l h :=
  ⟨completion hl hh, by norm_num [witness,induced], fun t ht r s =>
    have ha : axisA s r = axisA r s := by rw [axisA, axisA, add_comm]
    have hb : azX (axisB s r) (1+t) = azX (axisB r s) (1+t) :=
      by simp only [axisB, azX, mul_pow, sub_sq_comm s r]
    by simp only [linear_eq t r s (hl.trans_le ht.1) (ht.2.trans_lt hh),
         linear_eq t s r (hl.trans_le ht.1) (ht.2.trans_lt hh),
         modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode7m0, mode7m2, mode7m4, mode7m6, mode8m0, mode8m2, mode8m4, mode8m6, mode8m8, ha, hb]⟩

end RowCap0
end T22.Force
