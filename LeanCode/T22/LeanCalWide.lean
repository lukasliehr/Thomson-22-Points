import T22.PriceCapStage
import T22.MomentWideAccounting
import T22.FaceWideClose255
import T22.FaceWideClose257
import T22.FaceWideClose258
import T22.FaceWideClose259
import T22.FaceWideClose260
import T22.FaceWideClose261
import T22.FaceWideClose263
import T22.FaceWideClose334
import T22.FaceWideClose338
import T22.FaceWideClose339
import T22.FaceWideClose342
import T22.FaceWideClose345
import T22.FaceWideClose347
import T22.FaceWideClose353
import T22.FaceWideClose374
import T22.FaceWideClose387
import T22.FaceWideClose403
import T22.FaceWideClose412
import T22.FaceWideClose442
import T22.FaceWideClose452
import T22.FaceWideClose453
import T22.FaceWideClose456
import T22.FaceWideClose457
import T22.FaceWideClose458
import T22.FaceWideClose459
import T22.FaceWideClose460
import T22.FaceWideClose939
import T22.FaceWideClose1963
import T22.FaceWideClose1964
import T22.FaceWideClose1965
import T22.FaceWideClose1966
import T22.FaceWideClose2014
import T22.FaceWideClose2018
import T22.FaceWideClose2729
import T22.FaceWideClose2735
import T22.FaceWideClose4010
import T22.FaceWideClose4012
import T22.FaceWideClose4422
import T22.FaceWideClose4848
import T22.FaceWideClose4998
import T22.FaceWideClose5002
import T22.FaceWideClose5163
import T22.FaceWideClose5185
import T22.FaceWideClose5186
import T22.FaceWideClose5189
import T22.FaceWideClose5190
import T22.FaceWideClose5191
import T22.FaceWideClose5192
import T22.FaceWideClose5849
import T22.FaceWideClose5985
import T22.FaceWideClose5993
import T22.FaceWideClose5994
import T22.FaceWideClose5996
import T22.FaceWideClose5998
import T22.FaceWideClose6001
import T22.FaceWideClose6003
import T22.FaceWideClose6018
import T22.FaceWideClose6028
import T22.FaceWideClose6668
import T22.FaceWideClose6671
import T22.FaceWideClose6672
import T22.FaceWideClose6673
import T22.FaceWideClose6676
import T22.FaceWideClose6677
import T22.FaceWideClose6678
import T22.FaceWideClose6804
import T22.FaceWideClose6926
import T22.FaceWideClose6938
import T22.FaceWideClose7039
import T22.FaceWideClose7044
import T22.FaceWideClose7053
import T22.FaceWideClose7061
import T22.FaceWideClose7128
import T22.FaceWideClose7132
import T22.FaceWideClose7134
import T22.FaceWideClose7135
import T22.FaceWideClose7139
import T22.FaceWideClose7140
import T22.FaceWideClose7144
import T22.FaceWideClose7145
import T22.FaceWideClose7148
import T22.FaceWideClose7149
import T22.FaceWideClose7150
import T22.FaceWideClose7963
import T22.FaceWideClose7965
import T22.FaceWideClose8867
import T22.FaceWideClose8869
import T22.FaceWideClose9326
import T22.FaceWideClose9328
import T22.FaceWideClose9329
import T22.FaceWideClose10152
import T22.FaceWideClose10155
import T22.FaceWideClose10243
import T22.FaceWideClose10329
import T22.FaceWideClose10334
import T22.FaceWideClose10345
import T22.FaceWideClose10347
import T22.FaceWideClose10365
import T22.FaceWideClose10368
import T22.FaceWideClose10378
import T22.FaceWideClose10409
import T22.FaceWideClose10412
import T22.FaceWideClose10418
import T22.FaceWideClose10425
import T22.FaceWideClose11323
import T22.FaceWideClose12037
import T22.FaceWideClose12040
import T22.FaceWideClose12043
import T22.FaceWideClose12044
import T22.FaceWideClose12217
import T22.FaceWideClose12257
import T22.FaceWideClose12264
import T22.FaceWideClose12269
import T22.FaceWideClose12275
import T22.FaceWideClose12277
import T22.FaceWideClose12278
import T22.FaceWideClose13736
import T22.FaceWideClose14037
import T22.FaceWideClose14094
import T22.FaceWideClose14095
import T22.FaceWideClose14096
import T22.FaceWideClose14097
import T22.FaceWideClose14100
import T22.FaceWideClose14104
import T22.FaceWideClose14173
import T22.FaceWideClose14174
import T22.FaceWideClose14176
import T22.FaceWideClose14217
import T22.FaceWideClose14236
import T22.FaceWideClose14293
import T22.FaceWideClose15325
import T22.FaceWideClose15423
import T22.FaceWideClose15459
import T22.FaceWideClose15461
import T22.FaceWideClose15470
import T22.FaceWideClose15502
import T22.FaceWideClose15538
import T22.FaceWideClose15540
import T22.FaceWideClose15560
import T22.FaceWideClose15576
import T22.FaceWideClose15602
import T22.FaceWideClose15603
import T22.FaceWideClose15604
import T22.FaceWideClose15612
import T22.FaceWideClose15618
import T22.FaceWideClose15620
import T22.FaceWideClose15636
import T22.FaceWideClose15639

/-! Use the completed degree bound on the late weak rows. Each
retained index has its original energy comparison. Every omitted
index is certified ineligible by its actual labelled graph. -/
noncomputable section
namespace T22.Price.Cal.Compact
open Stages Chart.Cap
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def retained : List ℕ := [255,257,258,259,260,261,263,334,338,339,342,345,347,353,374,387,403,412,442,452,453,456,457,458,459,460,939,1963,1964,1965,1966,2014,2018,2729,2735,4010,4012,4422,4848,4998,5002,5163,5185,5186,5189,5190,5191,5192,5849,5985,5993,5994,5996,5998,6001,6003,6018,6028,6668,6671,6672,6673,6676,6677,6678,6804,6926,6938,7039,7044,7053,7061,7128,7132,7134,7135,7139,7140,7144,7145,7148,7149,7150,7963,7965,8867,8869,9326,9328,9329,10152,10155,10243,10329,10334,10345,10347,10365,10368,10378,10409,10412,10418,10425,11323,12037,12040,12043,12044,12217,12257,12264,12269,12275,12277,12278,13736,14037,14094,14095,14096,14097,14100,14104,14173,14174,14176,14217,14236,14293,15325,15423,15459,15461,15470,15502,15538,15540,15560,15576,15602,15603,15604,15612,15618,15620,15636,15639]

private theorem receipts : Wide.Accounted retained :=
  Wide.Accounted.step (i:=255) Wide.closed255 <|
  Wide.Accounted.step (i:=257) Wide.closed257 <|
  Wide.Accounted.step (i:=258) Wide.closed258 <|
  Wide.Accounted.step (i:=259) Wide.closed259 <|
  Wide.Accounted.step (i:=260) Wide.closed260 <|
  Wide.Accounted.step (i:=261) Wide.closed261 <|
  Wide.Accounted.step (i:=263) Wide.closed263 <|
  Wide.Accounted.step (i:=334) Wide.closed334 <|
  Wide.Accounted.step (i:=338) Wide.closed338 <|
  Wide.Accounted.step (i:=339) Wide.closed339 <|
  Wide.Accounted.step (i:=342) Wide.closed342 <|
  Wide.Accounted.step (i:=345) Wide.closed345 <|
  Wide.Accounted.step (i:=347) Wide.closed347 <|
  Wide.Accounted.step (i:=353) Wide.closed353 <|
  Wide.Accounted.step (i:=374) Wide.closed374 <|
  Wide.Accounted.step (i:=387) Wide.closed387 <|
  Wide.Accounted.step (i:=403) Wide.closed403 <|
  Wide.Accounted.step (i:=412) Wide.closed412 <|
  Wide.Accounted.step (i:=442) Wide.closed442 <|
  Wide.Accounted.step (i:=452) Wide.closed452 <|
  Wide.Accounted.step (i:=453) Wide.closed453 <|
  Wide.Accounted.step (i:=456) Wide.closed456 <|
  Wide.Accounted.step (i:=457) Wide.closed457 <|
  Wide.Accounted.step (i:=458) Wide.closed458 <|
  Wide.Accounted.step (i:=459) Wide.closed459 <|
  Wide.Accounted.step (i:=460) Wide.closed460 <|
  Wide.Accounted.step (i:=939) Wide.closed939 <|
  Wide.Accounted.step (i:=1963) Wide.closed1963 <|
  Wide.Accounted.step (i:=1964) Wide.closed1964 <|
  Wide.Accounted.step (i:=1965) Wide.closed1965 <|
  Wide.Accounted.step (i:=1966) Wide.closed1966 <|
  Wide.Accounted.step (i:=2014) Wide.closed2014 <|
  Wide.Accounted.step (i:=2018) Wide.closed2018 <|
  Wide.Accounted.step (i:=2729) Wide.closed2729 <|
  Wide.Accounted.step (i:=2735) Wide.closed2735 <|
  Wide.Accounted.step (i:=4010) Wide.closed4010 <|
  Wide.Accounted.step (i:=4012) Wide.closed4012 <|
  Wide.Accounted.step (i:=4422) Wide.closed4422 <|
  Wide.Accounted.step (i:=4848) Wide.closed4848 <|
  Wide.Accounted.step (i:=4998) Wide.closed4998 <|
  Wide.Accounted.step (i:=5002) Wide.closed5002 <|
  Wide.Accounted.step (i:=5163) Wide.closed5163 <|
  Wide.Accounted.step (i:=5185) Wide.closed5185 <|
  Wide.Accounted.step (i:=5186) Wide.closed5186 <|
  Wide.Accounted.step (i:=5189) Wide.closed5189 <|
  Wide.Accounted.step (i:=5190) Wide.closed5190 <|
  Wide.Accounted.step (i:=5191) Wide.closed5191 <|
  Wide.Accounted.step (i:=5192) Wide.closed5192 <|
  Wide.Accounted.step (i:=5849) Wide.closed5849 <|
  Wide.Accounted.step (i:=5985) Wide.closed5985 <|
  Wide.Accounted.step (i:=5993) Wide.closed5993 <|
  Wide.Accounted.step (i:=5994) Wide.closed5994 <|
  Wide.Accounted.step (i:=5996) Wide.closed5996 <|
  Wide.Accounted.step (i:=5998) Wide.closed5998 <|
  Wide.Accounted.step (i:=6001) Wide.closed6001 <|
  Wide.Accounted.step (i:=6003) Wide.closed6003 <|
  Wide.Accounted.step (i:=6018) Wide.closed6018 <|
  Wide.Accounted.step (i:=6028) Wide.closed6028 <|
  Wide.Accounted.step (i:=6668) Wide.closed6668 <|
  Wide.Accounted.step (i:=6671) Wide.closed6671 <|
  Wide.Accounted.step (i:=6672) Wide.closed6672 <|
  Wide.Accounted.step (i:=6673) Wide.closed6673 <|
  Wide.Accounted.step (i:=6676) Wide.closed6676 <|
  Wide.Accounted.step (i:=6677) Wide.closed6677 <|
  Wide.Accounted.step (i:=6678) Wide.closed6678 <|
  Wide.Accounted.step (i:=6804) Wide.closed6804 <|
  Wide.Accounted.step (i:=6926) Wide.closed6926 <|
  Wide.Accounted.step (i:=6938) Wide.closed6938 <|
  Wide.Accounted.step (i:=7039) Wide.closed7039 <|
  Wide.Accounted.step (i:=7044) Wide.closed7044 <|
  Wide.Accounted.step (i:=7053) Wide.closed7053 <|
  Wide.Accounted.step (i:=7061) Wide.closed7061 <|
  Wide.Accounted.step (i:=7128) Wide.closed7128 <|
  Wide.Accounted.step (i:=7132) Wide.closed7132 <|
  Wide.Accounted.step (i:=7134) Wide.closed7134 <|
  Wide.Accounted.step (i:=7135) Wide.closed7135 <|
  Wide.Accounted.step (i:=7139) Wide.closed7139 <|
  Wide.Accounted.step (i:=7140) Wide.closed7140 <|
  Wide.Accounted.step (i:=7144) Wide.closed7144 <|
  Wide.Accounted.step (i:=7145) Wide.closed7145 <|
  Wide.Accounted.step (i:=7148) Wide.closed7148 <|
  Wide.Accounted.step (i:=7149) Wide.closed7149 <|
  Wide.Accounted.step (i:=7150) Wide.closed7150 <|
  Wide.Accounted.step (i:=7963) Wide.closed7963 <|
  Wide.Accounted.step (i:=7965) Wide.closed7965 <|
  Wide.Accounted.step (i:=8867) Wide.closed8867 <|
  Wide.Accounted.step (i:=8869) Wide.closed8869 <|
  Wide.Accounted.step (i:=9326) Wide.closed9326 <|
  Wide.Accounted.step (i:=9328) Wide.closed9328 <|
  Wide.Accounted.step (i:=9329) Wide.closed9329 <|
  Wide.Accounted.step (i:=10152) Wide.closed10152 <|
  Wide.Accounted.step (i:=10155) Wide.closed10155 <|
  Wide.Accounted.step (i:=10243) Wide.closed10243 <|
  Wide.Accounted.step (i:=10329) Wide.closed10329 <|
  Wide.Accounted.step (i:=10334) Wide.closed10334 <|
  Wide.Accounted.step (i:=10345) Wide.closed10345 <|
  Wide.Accounted.step (i:=10347) Wide.closed10347 <|
  Wide.Accounted.step (i:=10365) Wide.closed10365 <|
  Wide.Accounted.step (i:=10368) Wide.closed10368 <|
  Wide.Accounted.step (i:=10378) Wide.closed10378 <|
  Wide.Accounted.step (i:=10409) Wide.closed10409 <|
  Wide.Accounted.step (i:=10412) Wide.closed10412 <|
  Wide.Accounted.step (i:=10418) Wide.closed10418 <|
  Wide.Accounted.step (i:=10425) Wide.closed10425 <|
  Wide.Accounted.step (i:=11323) Wide.closed11323 <|
  Wide.Accounted.step (i:=12037) Wide.closed12037 <|
  Wide.Accounted.step (i:=12040) Wide.closed12040 <|
  Wide.Accounted.step (i:=12043) Wide.closed12043 <|
  Wide.Accounted.step (i:=12044) Wide.closed12044 <|
  Wide.Accounted.step (i:=12217) Wide.closed12217 <|
  Wide.Accounted.step (i:=12257) Wide.closed12257 <|
  Wide.Accounted.step (i:=12264) Wide.closed12264 <|
  Wide.Accounted.step (i:=12269) Wide.closed12269 <|
  Wide.Accounted.step (i:=12275) Wide.closed12275 <|
  Wide.Accounted.step (i:=12277) Wide.closed12277 <|
  Wide.Accounted.step (i:=12278) Wide.closed12278 <|
  Wide.Accounted.step (i:=13736) Wide.closed13736 <|
  Wide.Accounted.step (i:=14037) Wide.closed14037 <|
  Wide.Accounted.step (i:=14094) Wide.closed14094 <|
  Wide.Accounted.step (i:=14095) Wide.closed14095 <|
  Wide.Accounted.step (i:=14096) Wide.closed14096 <|
  Wide.Accounted.step (i:=14097) Wide.closed14097 <|
  Wide.Accounted.step (i:=14100) Wide.closed14100 <|
  Wide.Accounted.step (i:=14104) Wide.closed14104 <|
  Wide.Accounted.step (i:=14173) Wide.closed14173 <|
  Wide.Accounted.step (i:=14174) Wide.closed14174 <|
  Wide.Accounted.step (i:=14176) Wide.closed14176 <|
  Wide.Accounted.step (i:=14217) Wide.closed14217 <|
  Wide.Accounted.step (i:=14236) Wide.closed14236 <|
  Wide.Accounted.step (i:=14293) Wide.closed14293 <|
  Wide.Accounted.step (i:=15325) Wide.closed15325 <|
  Wide.Accounted.step (i:=15423) Wide.closed15423 <|
  Wide.Accounted.step (i:=15459) Wide.closed15459 <|
  Wide.Accounted.step (i:=15461) Wide.closed15461 <|
  Wide.Accounted.step (i:=15470) Wide.closed15470 <|
  Wide.Accounted.step (i:=15502) Wide.closed15502 <|
  Wide.Accounted.step (i:=15538) Wide.closed15538 <|
  Wide.Accounted.step (i:=15540) Wide.closed15540 <|
  Wide.Accounted.step (i:=15560) Wide.closed15560 <|
  Wide.Accounted.step (i:=15576) Wide.closed15576 <|
  Wide.Accounted.step (i:=15602) Wide.closed15602 <|
  Wide.Accounted.step (i:=15603) Wide.closed15603 <|
  Wide.Accounted.step (i:=15604) Wide.closed15604 <|
  Wide.Accounted.step (i:=15612) Wide.closed15612 <|
  Wide.Accounted.step (i:=15618) Wide.closed15618 <|
  Wide.Accounted.step (i:=15620) Wide.closed15620 <|
  Wide.Accounted.step (i:=15636) Wide.closed15636 <|
  Wide.Accounted.step (i:=15639) Wide.closed15639 <|
  Wide.Accounted.nil

private def covered (i : ℕ) :=
  retained.contains i || MeshGate.skip 3 (Census.weak.row i)

private theorem completeWide : remaining.all (fun t => covered t.1) = true := by decide +kernel

theorem wide (i r) (hr : (i,r) ∈ remaining)
    (he : MeshGate.Eligible 3 (Census.weak.row i)) : Wide.ClosedAt i :=
  have ok : covered i = true := List.all_eq_true.mp completeWide (i,r) hr
  ((Bool.or_eq_true _ _).mp ok).elim
    (fun h => receipts.get (List.contains_iff_mem.mp h))
    (fun h => (MeshGate.reject h he).elim)

variable {c f d e i : ℕ} {Y : Config}

theorem close
    (b : MeshGate.Window 3 0 Census.weak.size)
    (u : Chart.Cap.Window after_charts after_cuts 0 Census.weak.size)
    (v : Chart.Cap.Window after_cuts after_deep 0 Census.weak.size)
    (w : Chart.Cap.Window after_deep after_slices 0 Census.weak.size)
    (s : Witness Y (Census.weak.row i)) (he : MeshGate.Eligible 3 (Census.weak.row i))
    (hi : i < Census.weak.size) (hd : ∀ r, Census.weak.row i ≠ Census.weak.row (Census.index r)) :
    ceiling < energy Y :=
  have ht := MeshGate.live s.s s.c s.weak s.three he
  have hg : after_global.testBit i = true := Bool.eq_true_of_not_eq_false fun bad =>
    let ⟨_,hs⟩ := Cal.Compact.valid i hi bad s.s.toValidCounts he
    (calibrated_excludes hs s.s s.c s.weak).not_ge s.s.bound
  have ha := advance (base (MeshGate.direct b)) s ht hi hg
  have hc := advance u s ht hi ha
  have hd' := advance v s ht hi hc
  have hs := advance w s ht hi hd'
  (Stages.cases hi hs hd).elim
    (fun eq =>
      have hit := (congrArg Census.weak.row eq).trans ref_label
      have r : Moment.Marked.Context Y Census.refCode := hit ▸ s.toContext
      let ⟨j,hj⟩ := first_orbit r.weak
      orbitBounds j Y r hj)
    (fun ⟨r,hr⟩ => wide i r hr he Y s.toContext)

theorem closeGraph
    (b : MeshGate.Window 3 0 Census.weak.size)
    (u : Chart.Cap.Window after_charts after_cuts 0 Census.weak.size)
    (v : Chart.Cap.Window after_cuts after_deep 0 Census.weak.size)
    (w : Chart.Cap.Window after_deep after_slices 0 Census.weak.size)
    (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r))
    (three : Census.Three.ThreeBound Y) (he : MeshGate.Eligible 3 q)
    (hh : (∑ i, (actual Y q i).card) ≤ 10) : ceiling < energy Y :=
  let ⟨_,hi,eq⟩ := hm
  have hc : Witness Y q := ⟨⟨hy,hb,hf,hn⟩,three,hh⟩
  close b u v w (eq.symm ▸ hc) (eq.symm ▸ he) hi (eq.symm ▸ hd)

theorem finish (h : MeshGate.Pending 3 c f d e)
    (b : MeshGate.Window 3 0 c)
    (u : Chart.Cap.Window after_charts after_cuts 0 f)
    (v : Chart.Cap.Window after_cuts after_deep 0 d)
    (w : Chart.Cap.Window after_deep after_slices 0 e)
    (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r))
    (three : Census.Three.ThreeBound Y) (he : MeshGate.Eligible 3 q)
    (hh : (∑ i, (actual Y q i).card) ≤ 10) : ceiling < energy Y :=
  closeGraph (MeshGate.join b h.charts) (Chart.Cap.append u (base h.cuts))
    (Chart.Cap.append v (base h.deep)) (Chart.Cap.append w (base h.slices))
    Y q hy hb hf hn hm hd three he hh

end T22.Price.Cal.Compact
#print axioms T22.Price.Cal.Compact.wide
#print axioms T22.Price.Cal.Compact.closeGraph
#print axioms T22.Price.Cal.Compact.finish
