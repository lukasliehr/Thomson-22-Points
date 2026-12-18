import T22.FaceTangent

/-!
# Uniform charge on either side of a chosen diagonal
The 60 positive coefficients provide a Bernstein certificate of
multidegree (4,3,2). Removing a nonnegative multiple of the plane
constraint avoids interval subdivision.
-/
noncomputable section
namespace T22.Drawing.Filter

def gram (t u v : ℝ) := 1-u^2-t^2-v^2+2*t*u*v
def S (t u v : ℝ) := 1+t-u-v
def margin (t u v : ℝ) := gram t u v - 0.817^2*(4*(1-u)*(1-v)-S t u v^2)
def charge (t u v : ℝ) := 0.4*(v-t*u)+0.19*S t u v

set_option maxHeartbeats 4000000 in
def certificate (I J K : ℝ) : ℝ :=
  (2529284032689117452 * (1-I)^4 * (1-J)^3 * (1-K)^2) +
  (2918289717400124704 * (1-I)^4 * (1-J)^3 * K * (1-K)) +
  (6934789911007252 * (1-I)^4 * (1-J)^3 * K^2) +
  (7291515975468817306 * (1-I)^4 * J * (1-J)^2 * (1-K)^2) +
  (8404328065164313612 * (1-I)^4 * J * (1-J)^2 * K * (1-K)) +
  (292460185295496306 * (1-I)^4 * J * (1-J)^2 * K^2) +
  (5783943396316499856 * (1-I)^4 * J^2 * (1-J) * (1-K)^2) +
  (6283035625020688312 * (1-I)^4 * J^2 * (1-J) * K * (1-K)) +
  (4601104304188456 * (1-I)^4 * J^2 * (1-J) * K^2) +
  (1347572233536800002 * (1-I)^4 * J^3 * (1-K)^2) +
  (1448718837256499404 * (1-I)^4 * J^3 * K * (1-K)) +
  (44936488919699402 * (1-I)^4 * J^3 * K^2) +
  (9602888353043673809 * I * (1-I)^3 * (1-J)^3 * (1-K)^2) +
  (11265161887322917018 * I * (1-I)^3 * (1-J)^3 * K * (1-K)) +
  (3645643079243209 * I * (1-I)^3 * (1-J)^3 * K^2) +
  (27911496589063491127 * I * (1-I)^3 * J * (1-J)^2 * (1-K)^2) +
  (32884759508736719254 * I * (1-I)^3 * J * (1-J)^2 * K * (1-K)) +
  (1300822366073228127 * I * (1-I)^3 * J * (1-J)^2 * K^2) +
  (22117366959462396027 * I * (1-I)^3 * J^2 * (1-J) * (1-K)^2) +
  (24512554156437557854 * I * (1-I)^3 * J^2 * (1-J) * K * (1-K)) +
  (26189763375161827 * I * (1-I)^3 * J^2 * (1-J) * K^2) +
  (5112201843442578709 * I * (1-I)^3 * J^3 * (1-K)^2) +
  (5499842775023755618 * I * (1-I)^3 * J^3 * K * (1-K)) +
  (32456160381176909 * I * (1-I)^3 * J^3 * K^2) +
  (13746275913548159382 * I^2 * (1-I)^2 * (1-J)^3 * (1-K)^2) +
  (16452592377349288164 * I^2 * (1-I)^2 * (1-J)^3 * K * (1-K)) +
  (22858159001128782 * I^2 * (1-I)^2 * (1-J)^3 * K^2) +
  (40345288073090022696 * I^2 * (1-I)^2 * J * (1-J)^2 * (1-K)^2) +
  (48878520456681982392 * I^2 * (1-I)^2 * J * (1-J)^2 * K * (1-K)) +
  (2438022149191959696 * I^2 * (1-I)^2 * J * (1-J)^2 * K^2) +
  (32022135174329784846 * I^2 * (1-I)^2 * J^2 * (1-J) * (1-K)^2) +
  (36627037318904535492 * I^2 * (1-I)^2 * J^2 * (1-J) * K * (1-K)) +
  (464856590174750646 * I^2 * (1-I)^2 * J^2 * (1-J) * K^2) +
  (7378287694787921532 * I^2 * (1-I)^2 * J^3 * (1-K)^2) +
  (8111438599571841264 * I^2 * (1-I)^2 * J^3 * K * (1-K)) +
  (4857279983919732 * I^2 * (1-I)^2 * J^3 * K^2) +
  (8768426578578290525 * I^3 * (1-I) * (1-J)^3 * (1-K)^2) +
  (10717665322043370850 * I^3 * (1-I) * (1-J)^3 * K * (1-K)) +
  (29922228265080325 * I^3 * (1-I) * (1-J)^3 * K^2) +
  (26024361320434411375 * I^3 * (1-I) * J * (1-J)^2 * (1-K)^2) +
  (32524496726950201750 * I^3 * (1-I) * J * (1-J)^2 * K * (1-K)) +
  (2045628980915790375 * I^3 * (1-I) * J * (1-J)^2 * K^2) +
  (20730154095107951175 * I^3 * (1-I) * J^2 * (1-J) * (1-K)^2) +
  (24652976747718290950 * I^3 * (1-I) * J^2 * (1-J) * K * (1-K)) +
  (771759347010339775 * I^3 * (1-I) * J^2 * (1-J) * K^2) +
  (4777662473251830325 * I^3 * (1-I) * J^3 * (1-K)^2) +
  (5453031582811460050 * I^3 * (1-I) * J^3 * K * (1-K)) +
  (59495714359629725 * I^3 * (1-I) * J^3 * K^2) +
  (2095754985384687500 * I^4 * (1-J)^3 * (1-K)^2) +
  (2611945114616875000 * I^4 * (1-J)^3 * K * (1-K)) +
  (3774922432187500 * I^4 * (1-J)^3 * K^2) +
  (6299053860939062500 * I^4 * J * (1-J)^2 * (1-K)^2) +
  (8126407713840625000 * I^4 * J * (1-J)^2 * K * (1-K)) +
  (615969012501562500 * I^4 * J * (1-J)^2 * K^2) +
  (5041442483924062500 * I^4 * J^2 * (1-J) * (1-K)^2) +
  (6255457960230625000 * I^4 * J^2 * (1-J) * K * (1-K)) +
  (328491415906562500 * I^4 * J^2 * (1-J) * K^2) +
  (1164004388369687500 * I^4 * J^3 * (1-K)^2) +
  (1392716921006875000 * I^4 * J^3 * K * (1-K)) +
  (42158105837187500 * I^4 * J^3 * K^2)

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem certificate_nonneg {I J K : ℝ} (hi : I ∈ Set.Icc (0:ℝ) 1)
    (hj : J ∈ Set.Icc (0:ℝ) 1) (hk : K ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ certificate I J K :=
  have i₀ := hi.1
  have j₀ := hj.1
  have k₀ := hk.1
  have i₁ := sub_nonneg.mpr hi.2
  have j₁ := sub_nonneg.mpr hj.2
  have k₁ := sub_nonneg.mpr hk.2
  by unfold certificate; positivity

theorem identity (I J K : ℝ) :
    let t := 0.334978 + 0.140022*I
    let u := 0.515 + 0.28*J
    let v := 0.515 + 0.28*K
    certificate I J K = 25000000000000000000 * (0.4939^2 * gram t u v -
      charge t u v ^ 2 - (0.28+J/2-I/5)*margin t u v) :=
  by
    dsimp only [certificate,gram,S,margin,charge]
    ring

theorem lower_sq {t u v : ℝ} (ht : t ∈ Set.Icc (0.334978 : ℝ) 0.475)
    (hu : u ∈ Set.Icc (0.515 : ℝ) 0.795) (hv : v ∈ Set.Icc (0.515 : ℝ) 0.795)
    (hm : 0 ≤ margin t u v) : charge t u v ^ 2 ≤ 0.4939^2 * gram t u v :=
  let I := (t-0.334978)/0.140022
  let J := (u-0.515)/0.28
  let K := (v-0.515)/0.28
  have hi : I ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) (by norm_num),(div_le_one (by norm_num)).mpr (by linarith only [ht.2])⟩
  have hj : J ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hu.1) (by norm_num),(div_le_one (by norm_num)).mpr (by linarith only [hu.2])⟩
  have hk : K ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hv.1) (by norm_num),(div_le_one (by norm_num)).mpr (by linarith only [hv.2])⟩
  have he := identity I J K
  have h₁ : 0.334978+0.140022*I = t := by unfold I;ring
  have h₂ : 0.515+0.28*J = u := by unfold J;ring
  have h₃ : 0.515+0.28*K = v := by unfold K;ring
  have h₄ := mul_nonneg (show 0 ≤ 0.28+J/2-I/5 by linarith only [hj.1,hi.2]) hm
  by
    dsimp only at he
    rw [h₁,h₂,h₃] at he
    linarith only [certificate_nonneg hi hj hk,he,h₄]

end T22.Drawing.Filter
