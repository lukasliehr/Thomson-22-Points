import T22.SplitReady16
import T22.SplitBand16_0000
import T22.SplitBand16_0001
import T22.SplitBand16_0002
import T22.SplitBand16_0003
import T22.SplitBand16_0004
import T22.SplitBand16_0005
import T22.SplitBand16_0006
import T22.SplitBand16_0007
import T22.SplitBand16_0008
import T22.SplitBand16_0009
import T22.SplitBand16_0010
import T22.SplitBand16_0011
import T22.SplitBand16_0012
import T22.SplitBand16_0013
import T22.SplitBand16_0014
import T22.SplitBand16_0015
import T22.SplitBand16_0016
import T22.SplitBand16_0017
import T22.SplitBand16_0018
import T22.SplitBand16_0019
import T22.SplitBand16_0020
import T22.SplitBand16_0021
import T22.SplitBand16_0022
import T22.SplitBand16_0023
import T22.SplitBand16_0024
import T22.SplitBand16_0025
import T22.SplitBand16_0026
import T22.SplitBand16_0027
import T22.SplitBand16_0028
import T22.SplitBand16_0029
import T22.SplitBand16_0030
import T22.SplitBand16_0031
import T22.SplitBand16_0032
import T22.SplitBand16_0033
import T22.SplitBand16_0034
import T22.SplitBand16_0035
import T22.SplitBand16_0036
import T22.SplitBand16_0037
import T22.SplitBand16_0038
import T22.SplitBand16_0039
import T22.SplitBand16_0040
import T22.SplitBand16_0041
import T22.SplitBand16_0042
import T22.SplitBand16_0043
import T22.SplitBand16_0044
import T22.SplitBand16_0045
import T22.SplitBand16_0046
import T22.SplitBand16_0047
import T22.SplitBand16_0048
import T22.SplitBand16_0049
import T22.SplitBand16_0050
import T22.SplitBand16_0051
import T22.SplitBand16_0052
import T22.SplitBand16_0053
import T22.SplitBand16_0054
import T22.SplitBand16_0055
import T22.SplitBand16_0056
import T22.SplitBand16_0057
import T22.SplitBand16_0058
import T22.SplitBand16_0059
import T22.SplitBand16_0060
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
theorem joint17 : Flat.Slice flat16 flat17 16 0 30926 :=
  (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_0 (Flat.Slice.join range16_512 range16_1024)) (Flat.Slice.join (Flat.Slice.join range16_1536 range16_2048) (Flat.Slice.join range16_2560 range16_3072))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_3584 range16_4096) (Flat.Slice.join range16_4608 range16_5120)) (Flat.Slice.join (Flat.Slice.join range16_5632 range16_6144) (Flat.Slice.join range16_6656 range16_7168)))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_7680 (Flat.Slice.join range16_8192 range16_8704)) (Flat.Slice.join (Flat.Slice.join range16_9216 range16_9728) (Flat.Slice.join range16_10240 range16_10752))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_11264 range16_11776) (Flat.Slice.join range16_12288 range16_12800)) (Flat.Slice.join (Flat.Slice.join range16_13312 range16_13824) (Flat.Slice.join range16_14336 range16_14848))))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_15360 (Flat.Slice.join range16_15872 range16_16384)) (Flat.Slice.join (Flat.Slice.join range16_16896 range16_17408) (Flat.Slice.join range16_17920 range16_18432))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_18944 range16_19456) (Flat.Slice.join range16_19968 range16_20480)) (Flat.Slice.join (Flat.Slice.join range16_20992 range16_21504) (Flat.Slice.join range16_22016 range16_22528)))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_23040 range16_23552) (Flat.Slice.join range16_24064 range16_24576)) (Flat.Slice.join (Flat.Slice.join range16_25088 range16_25600) (Flat.Slice.join range16_26112 range16_26624))) (Flat.Slice.join (Flat.Slice.join (Flat.Slice.join range16_27136 range16_27648) (Flat.Slice.join range16_28160 range16_28672)) (Flat.Slice.join (Flat.Slice.join range16_29184 range16_29696) (Flat.Slice.join range16_30208 range16_30720))))))
theorem priority17 : PrefCovers 17 flat17.list := Flat.cover (n:=16) (by decide) priority16 joint17.full
theorem priority_count17 : flat17.list.length = 158428 := by simp [Flat.list,flat17]

end T22.Split.Layers
#print axioms T22.Split.Layers.priority17
