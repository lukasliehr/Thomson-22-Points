import T22.LocalSubsetP00_02
import T22.LocalSubsetP02_05
import T22.LocalSubsetP05_06
import T22.LocalSubsetP06_09
import T22.LocalSubsetP09_11
import T22.LocalSubsetP11_12
import T22.LocalSubsetP12_17
import T22.LocalSubsetP17_20
import T22.LocalSubsetP20_23
import T22.LocalSubsetP23_24
import T22.LocalSubsetP24_27
import T22.LocalSubsetP27_30
import T22.LocalSubsetP30_31
import T22.LocalSubsetP31_34
import T22.LocalSubsetP34_35
import T22.LocalSubsetP35_38
import T22.LocalSubsetP38_40
import T22.LocalSubsetP40_41
import T22.LocalSubsetP41_42
import T22.LocalSubsetP42_44
import T22.LocalSubsetP44_46
import T22.LocalSubsetP46_49
import T22.LocalSubsetP49_51
import T22.LocalSubsetP51_52
import T22.LocalSubsetP52_53
import T22.LocalSubsetP53_56
import T22.LocalSubsetP56_60
import T22.LocalSubsetP60_62
import T22.LocalSubsetP62_64
import T22.LocalSubsetP64_65
import T22.LocalSubsetP65_69
import T22.LocalSubsetP69_71
import T22.LocalSubsetP71_74
import T22.LocalSubsetP74_76
import T22.LocalSubsetP76_79
import T22.LocalSubsetP79_83
import T22.LocalSubsetP83_86
import T22.LocalSubsetP86_88
import T22.LocalSubsetP88_89
import T22.LocalSubsetP89_90
import T22.LocalSubsetP90_92
import T22.LocalSubsetP92_95
import T22.LocalSubsetP95_96

/-! The packed source covers all 98,282 graph slots. An eligible input
must match an exact weak destination unless a checked exclusion applies. -/
namespace T22.Price.Subset
set_option maxRecDepth 30000

theorem all : Window 0 96 :=
  (join (join (join (join (join through00_02 through02_05) (join through05_06 (join through06_09 through09_11))) (join (join through11_12 through12_17) (join through17_20 (join through20_23 through23_24)))) (join (join (join through24_27 through27_30) (join through30_31 (join through31_34 through34_35))) (join (join through35_38 (join through38_40 through40_41)) (join through41_42 (join through42_44 through44_46))))) (join (join (join (join through46_49 through49_51) (join through51_52 (join through52_53 through53_56))) (join (join through56_60 (join through60_62 through62_64)) (join through64_65 (join through65_69 through69_71)))) (join (join (join through71_74 through74_76) (join through76_79 (join through79_83 through83_86))) (join (join through86_88 (join through88_89 through89_90)) (join through90_92 (join through92_95 through95_96))))))

theorem consolidate {Y : Config} {q : ℕ} (s : Census.State Y q)
    (c : Compatible Y q) (hn : ¬Census.Full Y q)
    (e : MeshGate.Eligible 3 q) (hm : Census.split.has q) :
    Census.weak.has q :=
  finish all s c hn e hm

end T22.Price.Subset
#print axioms T22.Price.Subset.all
#print axioms T22.Price.Subset.consolidate
