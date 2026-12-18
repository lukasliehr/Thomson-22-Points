import T22.LocalWeakDerivative

/-! All three midpoint values are enclosed by rational constants.
Sixteen applications of the cosine double-angle identity reduce
angular calibration to a fourth-order Taylor bound. -/
namespace T22.Weak.Model
open Real
noncomputable section

private theorem double {l u x l' u' x' : ℝ} (h : l ≤ cos x ∧ cos x ≤ u)
    (hl : 0 ≤ l) (ha : l' ≤ 2*l^2-1) (hb : 2*u^2-1 ≤ u') (he : x' = 2*x) :
    l' ≤ cos x' ∧ cos x' ≤ u' :=
  by
    rw [he,cos_two_mul]
    exact ⟨by linarith only [ha,pow_le_pow_left₀ hl h.1 2],
      by linarith only [hb,pow_le_pow_left₀ (hl.trans h.1) h.2 2]⟩

set_option maxHeartbeats 4000000
private theorem glo : -0.0420964140 ≤ cos (1612905178/10^9) :=
  have h0 : 99999999969714983443457/10^23 ≤ cos ((1612905178/10^9:ℝ)/65536) ∧
      cos ((1612905178/10^9:ℝ)/65536) ≤ 99999999969714983447280/10^23 :=
    have e := Real.cos_bound (x := (1612905178/10^9:ℝ)/65536) (by norm_num)
    by norm_num at e; exact abs_le.mp e |>.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h1 : 99999999878859933792171/10^23 ≤ cos ((1612905178/10^9:ℝ)/32768) ∧
      cos ((1612905178/10^9:ℝ)/32768) ≤ 99999999878859933807464/10^23 :=
    double h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 99999999515439735462182/10^23 ≤ cos ((1612905178/10^9:ℝ)/16384) ∧
      cos ((1612905178/10^9:ℝ)/16384) ≤ 99999999515439735523355/10^23 :=
    double h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 99999998061758946544700/10^23 ≤ cos ((1612905178/10^9:ℝ)/8192) ∧
      cos ((1612905178/10^9:ℝ)/8192) ≤ 99999998061758946789393/10^23 :=
    double h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 99999992247035861314367/10^23 ≤ cos ((1612905178/10^9:ℝ)/4096) ∧
      cos ((1612905178/10^9:ℝ)/4096) ≤ 99999992247035862293140/10^23 :=
    double h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 99999968988144647426526/10^23 ≤ cos ((1612905178/10^9:ℝ)/2048) ∧
      cos ((1612905178/10^9:ℝ)/2048) ≤ 99999968988144651341619/10^23 :=
    double h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 99999875952597824409552/10^23 ≤ cos ((1612905178/10^9:ℝ)/1024) ∧
      cos ((1612905178/10^9:ℝ)/1024) ≤ 99999875952597840069920/10^23 :=
    double h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 99999503810699052797938/10^23 ≤ cos ((1612905178/10^9:ℝ)/512) ∧
      cos ((1612905178/10^9:ℝ)/512) ≤ 99999503810699115439333/10^23 :=
    double h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 99998015247720287639241/10^23 ≤ cos ((1612905178/10^9:ℝ)/256) ∧
      cos ((1612905178/10^9:ℝ)/256) ≤ 99998015247720538203579/10^23 :=
    double h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : 99992061069665982793432/10^23 ≤ cos ((1612905178/10^9:ℝ)/128) ∧
      cos ((1612905178/10^9:ℝ)/128) ≤ 99992061069666985030892/10^23 :=
    double h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : 99968245539196228141299/10^23 ≤ cos ((1612905178/10^9:ℝ)/64) ∧
      cos ((1612905178/10^9:ℝ)/64) ≤ 99968245539200236772872/10^23 :=
    double h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : 99873002323700531330862/10^23 ≤ cos ((1612905178/10^9:ℝ)/32) ∧
      cos ((1612905178/10^9:ℝ)/32) ≤ 99873002323716560765478/10^23 :=
    double h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : 99492331862997834615970/10^23 ≤ cos ((1612905178/10^9:ℝ)/16) ∧
      cos ((1612905178/10^9:ℝ)/16) ≤ 99492331863061870926397/10^23 :=
    double h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : 97974481990737883451119/10^23 ≤ cos ((1612905178/10^9:ℝ)/8) ∧
      cos ((1612905178/10^9:ℝ)/8) ≤ 97974481990992728325051/10^23 :=
    double h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : 91979982427068437157705/10^23 ≤ cos ((1612905178/10^9:ℝ)/4) ∧
      cos ((1612905178/10^9:ℝ)/4) ≤ 91979982428067168938167/10^23 :=
    double h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : 69206343345676370149102/10^23 ≤ cos ((1612905178/10^9:ℝ)/2) ∧
      cos ((1612905178/10^9:ℝ)/2) ≤ 69206343349350903413773/10^23 :=
    double h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : -4209640814407120028809/10^23 ≤ cos ((1612905178/10^9:ℝ)/1) ∧
      cos ((1612905178/10^9:ℝ)/1) ≤ -4209640804235079598541/10^23 :=
    double h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by rw [div_one] at h16; linarith only [h16.1]

private theorem ghi : cos (1612905190/10^9) ≤ -0.0420964141 :=
  have h0 : 99999999969714982992817/10^23 ≤ cos ((1612905190/10^9:ℝ)/65536) ∧
      cos ((1612905190/10^9:ℝ)/65536) ≤ 99999999969714982996639/10^23 :=
    have e := Real.cos_bound (x := (1612905190/10^9:ℝ)/65536) (by norm_num)
    by norm_num at e; exact abs_le.mp e |>.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h1 : 99999999878859931989611/10^23 ≤ cos ((1612905190/10^9:ℝ)/32768) ∧
      cos ((1612905190/10^9:ℝ)/32768) ≤ 99999999878859932004900/10^23 :=
    double h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 99999999515439728251942/10^23 ≤ cos ((1612905190/10^9:ℝ)/16384) ∧
      cos ((1612905190/10^9:ℝ)/16384) ≤ 99999999515439728313099/10^23 :=
    double h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 99999998061758917703741/10^23 ≤ cos ((1612905190/10^9:ℝ)/8192) ∧
      cos ((1612905190/10^9:ℝ)/8192) ≤ 99999998061758917948370/10^23 :=
    double h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 99999992247035745950533/10^23 ≤ cos ((1612905190/10^9:ℝ)/4096) ∧
      cos ((1612905190/10^9:ℝ)/4096) ≤ 99999992247035746929050/10^23 :=
    double h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 99999968988144185971226/10^23 ≤ cos ((1612905190/10^9:ℝ)/2048) ∧
      cos ((1612905190/10^9:ℝ)/2048) ≤ 99999968988144189885295/10^23 :=
    double h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 99999875952595978588924/10^23 ≤ cos ((1612905190/10^9:ℝ)/1024) ∧
      cos ((1612905190/10^9:ℝ)/1024) ≤ 99999875952595994245196/10^23 :=
    double h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 99999503810691669524585/10^23 ≤ cos ((1612905190/10^9:ℝ)/512) ∧
      cos ((1612905190/10^9:ℝ)/512) ≤ 99999503810691732149596/10^23 :=
    double h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 99998015247690754692369/10^23 ≤ cos ((1612905190/10^9:ℝ)/256) ∧
      cos ((1612905190/10^9:ℝ)/256) ≤ 99998015247691005191171/10^23 :=
    double h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : 99992061069547853350567/10^23 ≤ cos ((1612905190/10^9:ℝ)/128) ∧
      cos ((1612905190/10^9:ℝ)/128) ≤ 99992061069548855325889/10^23 :=
    double h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : 99968245538723747882696/10^23 ≤ cos ((1612905190/10^9:ℝ)/64) ∧
      cos ((1612905190/10^9:ℝ)/64) ≤ 99968245538727755465800/10^23 :=
    double h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : 99873002321811210430688/10^23 ≤ cos ((1612905190/10^9:ℝ)/32) ∧
      cos ((1612905190/10^9:ℝ)/32) ≤ 99873002321827235672760/10^23 :=
    double h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : 99492331855450148589910/10^23 ≤ cos ((1612905190/10^9:ℝ)/16) ∧
      cos ((1612905190/10^9:ℝ)/16) ≤ 99492331855514168151457/10^23 :=
    double h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : 97974481960700408136159/10^23 ≤ cos ((1612905190/10^9:ℝ)/8) ∧
      cos ((1612905190/10^9:ℝ)/8) ≤ 97974481960955186354667/10^23 :=
    double h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : 91979982309352193804039/10^23 ≤ cos ((1612905190/10^9:ℝ)/4) ∧
      cos ((1612905190/10^9:ℝ)/4) ≤ 91979982310350664362969/10^23 :=
    double h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : 69206342912574850624216/10^23 ≤ cos ((1612905190/10^9:ℝ)/2) ∧
      cos ((1612905190/10^9:ℝ)/2) ≤ 69206342916248422798108/10^23 :=
    double h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : -4209642013342014828207/10^23 ≤ cos ((1612905190/10^9:ℝ)/1) ∧
      cos ((1612905190/10^9:ℝ)/1) ≤ -4209642003172635004718/10^23 :=
    double h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by rw [div_one] at h16; linarith only [h16.2]

private theorem flo : 0.5641034927 ≤ cos (971449219/10^9) :=
  have h0 : 99999999989013727927611/10^23 ≤ cos ((971449219/10^9:ℝ)/65536) ∧
      cos ((971449219/10^9:ℝ)/65536) ≤ 99999999989013727928115/10^23 :=
    have e := Real.cos_bound (x := (971449219/10^9:ℝ)/65536) (by norm_num)
    by norm_num at e; exact abs_le.mp e |>.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h1 : 99999999956054911712857/10^23 ≤ cos ((971449219/10^9:ℝ)/32768) ∧
      cos ((971449219/10^9:ℝ)/32768) ≤ 99999999956054911714874/10^23 :=
    double h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 99999999824219646890051/10^23 ≤ cos ((971449219/10^9:ℝ)/16384) ∧
      cos ((971449219/10^9:ℝ)/16384) ≤ 99999999824219646898120/10^23 :=
    double h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 99999999296878588178178/10^23 ≤ cos ((971449219/10^9:ℝ)/8192) ∧
      cos ((971449219/10^9:ℝ)/8192) ≤ 99999999296878588210455/10^23 :=
    double h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 99999997187514362600306/10^23 ≤ cos ((971449219/10^9:ℝ)/4096) ∧
      cos ((971449219/10^9:ℝ)/4096) ≤ 99999997187514362729415/10^23 :=
    double h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 99999988750057608602733/10^23 ≤ cos ((971449219/10^9:ℝ)/2048) ∧
      cos ((971449219/10^9:ℝ)/2048) ≤ 99999988750057609119170/10^23 :=
    double h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 99999955000232965635008/10^23 ≤ cos ((971449219/10^9:ℝ)/1024) ∧
      cos ((971449219/10^9:ℝ)/1024) ≤ 99999955000232967700756/10^23 :=
    double h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 99999820000972362120694/10^23 ≤ cos ((971449219/10^9:ℝ)/512) ∧
      cos ((971449219/10^9:ℝ)/512) ≤ 99999820000972370383684/10^23 :=
    double h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 99999280004537441481787/10^23 ≤ cos ((971449219/10^9:ℝ)/256) ∧
      cos ((971449219/10^9:ℝ)/256) ≤ 99999280004537474533689/10^23 :=
    double h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : 99997120028517635249245/10^23 ≤ cos ((971449219/10^9:ℝ)/128) ∧
      cos ((971449219/10^9:ℝ)/128) ≤ 99997120028517767455902/10^23 :=
    double h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : 99988480279955255781664/10^23 ≤ cos ((971449219/10^9:ℝ)/64) ∧
      cos ((971449219/10^9:ℝ)/64) ≤ 99988480279955784593063/10^23 :=
    double h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : 99953923773900021312290/10^23 ≤ cos ((971449219/10^9:ℝ)/32) ∧
      cos ((971449219/10^9:ℝ)/32) ≤ 99953923773902136314217/10^23 :=
    double h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : 99815737555972317576304/10^23 ≤ cos ((971449219/10^9:ℝ)/16) ∧
      cos ((971449219/10^9:ℝ)/16) ≤ 99815737555980773685961/10^23 :=
    double h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : 99263629276854851401177/10^23 ≤ cos ((971449219/10^9:ℝ)/8) ∧
      cos ((971449219/10^9:ℝ)/8) ≤ 99263629276888613514069/10^23 :=
    double h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : 97065361944257511786434/10^23 ≤ cos ((971449219/10^9:ℝ)/4) ∧
      cos ((971449219/10^9:ℝ)/4) ≤ 97065361944391565780744/10^23 :=
    double h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : 88433689787394288172923/10^23 ≤ cos ((971449219/10^9:ℝ)/2) ∧
      cos ((971449219/10^9:ℝ)/2) ≤ 88433689787914768152036/10^23 :=
    double h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : 56410349788261696426221/10^23 ≤ cos ((971449219/10^9:ℝ)/1) ∧
      cos ((971449219/10^9:ℝ)/1) ≤ 56410349790102815026764/10^23 :=
    double h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by rw [div_one] at h16; linarith only [h16.1]

private theorem fhi : cos (971449232/10^9) ≤ 0.5641034926 :=
  have h0 : 99999999989013727633573/10^23 ≤ cos ((971449232/10^9:ℝ)/65536) ∧
      cos ((971449232/10^9:ℝ)/65536) ≤ 99999999989013727634077/10^23 :=
    have e := Real.cos_bound (x := (971449232/10^9:ℝ)/65536) (by norm_num)
    by norm_num at e; exact abs_le.mp e |>.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h1 : 99999999956054910536705/10^23 ≤ cos ((971449232/10^9:ℝ)/32768) ∧
      cos ((971449232/10^9:ℝ)/32768) ≤ 99999999956054910538722/10^23 :=
    double h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 99999999824219642185443/10^23 ≤ cos ((971449232/10^9:ℝ)/16384) ∧
      cos ((971449232/10^9:ℝ)/16384) ≤ 99999999824219642193512/10^23 :=
    double h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 99999999296878569359746/10^23 ≤ cos ((971449232/10^9:ℝ)/8192) ∧
      cos ((971449232/10^9:ℝ)/8192) ≤ 99999999296878569392023/10^23 :=
    double h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 99999997187514287326578/10^23 ≤ cos ((971449232/10^9:ℝ)/4096) ∧
      cos ((971449232/10^9:ℝ)/4096) ≤ 99999997187514287455687/10^23 :=
    double h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 99999988750057307507829/10^23 ≤ cos ((971449232/10^9:ℝ)/2048) ∧
      cos ((971449232/10^9:ℝ)/2048) ≤ 99999988750057308024266/10^23 :=
    double h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 99999955000231761255527/10^23 ≤ cos ((971449232/10^9:ℝ)/1024) ∧
      cos ((971449232/10^9:ℝ)/1024) ≤ 99999955000231763321276/10^23 :=
    double h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 99999820000967544604938/10^23 ≤ cos ((971449232/10^9:ℝ)/512) ∧
      cos ((971449232/10^9:ℝ)/512) ≤ 99999820000967552867932/10^23 :=
    double h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 99999280004518171453449/10^23 ≤ cos ((971449232/10^9:ℝ)/256) ∧
      cos ((971449232/10^9:ℝ)/256) ≤ 99999280004518204505367/10^23 :=
    double h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : 99997120028440555690866/10^23 ≤ cos ((971449232/10^9:ℝ)/128) ∧
      cos ((971449232/10^9:ℝ)/128) ≤ 99997120028440687897587/10^23 :=
    double h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : 99988480279646946427625/10^23 ≤ cos ((971449232/10^9:ℝ)/64) ∧
      cos ((971449232/10^9:ℝ)/64) ≤ 99988480279647475239280/10^23 :=
    double h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : 99953923772666925961634/10^23 ≤ cos ((971449232/10^9:ℝ)/32) ∧
      cos ((971449232/10^9:ℝ)/32) ≤ 99953923772669040964584/10^23 :=
    double h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : 99815737551042208828918/10^23 ≤ cos ((971449232/10^9:ℝ)/16) ∧
      cos ((971449232/10^9:ℝ)/16) ≤ 99815737551050664942664/10^23 :=
    double h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : 99263629257170753767604/10^23 ≤ cos ((971449232/10^9:ℝ)/8) ∧
      cos ((971449232/10^9:ℝ)/8) ≤ 99263629257204515896820/10^23 :=
    double h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : 97065361866100912988247/10^23 ≤ cos ((971449232/10^9:ℝ)/4) ∧
      cos ((971449232/10^9:ℝ)/4) ≤ 97065361866234967047345/10^23 :=
    double h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : 88433689483942346267967/10^23 ≤ cos ((971449232/10^9:ℝ)/2) ∧
      cos ((971449232/10^9:ℝ)/2) ≤ 88433689484462826498207/10^23 :=
    double h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : 56410348714846702435672/10^23 ≤ cos ((971449232/10^9:ℝ)/1) ∧
      cos ((971449232/10^9:ℝ)/1) ≤ 56410348716687821918221/10^23 :=
    double h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by rw [div_one] at h16; linarith only [h16.2]


theorem g_bounds :
    1612905178/10^9 ≤ Strong.angle 0.404989 0.655 0.655 ∧
    Strong.angle 0.404989 0.655 0.655 ≤ 1612905190/10^9 := by
  rw [Strong.angle,mul_self_sqrt (by norm_num)]
  have ha := Real.arccos_le_arccos glo
  have hb := Real.arccos_le_arccos ghi
  rw [arccos_cos (by norm_num) (by linarith only [pi_gt_three])] at ha hb
  exact ⟨ha.trans (Real.arccos_le_arccos (by norm_num)),
    (Real.arccos_le_arccos (by norm_num)).trans hb⟩

theorem f_bounds :
    971449219/10^9 ≤ Strong.angle 0.655 0.404989 0.655 ∧
    Strong.angle 0.655 0.404989 0.655 ≤ 971449232/10^9 := by
  rw [Strong.angle,← Real.sqrt_mul (by norm_num)]
  have ha := Real.arccos_le_arccos flo
  have hb := Real.arccos_le_arccos fhi
  rw [arccos_cos (by norm_num) (by linarith only [pi_gt_three])] at ha hb
  have hl : 0.690887771597 ≤ Real.sqrt ((1-0.404989^2)*(1-0.655^2)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hu : Real.sqrt ((1-0.404989^2)*(1-0.655^2)) ≤ 0.690887771598 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hp : 0 < Real.sqrt ((1-0.404989^2)*(1-0.655^2)) := lt_of_lt_of_le (by norm_num) hl
  exact ⟨ha.trans (Real.arccos_le_arccos ((div_le_iff₀ hp).mpr (by linarith only [hl]))),
    (Real.arccos_le_arccos ((le_div_iff₀ hp).mpr (by linarith only [hu]))).trans hb⟩

end
end T22.Weak.Model
