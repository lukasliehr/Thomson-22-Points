import T22.Pool0
import T22.Pool1
import T22.Pool2
import T22.Pool3
import T22.Pool4
import T22.Pool5
import T22.Pool6
import T22.Pool7

namespace T22.Census

noncomputable def pools : List Stream := [pool0,pool1,pool2,pool3,pool4,pool5,pool6,pool7]
def afterScalar (g : Nat) : Prop := ∃ p ∈ pools, p.has g
theorem pool_size : (pools.map Stream.size).sum = 1570068 := by decide +kernel

end T22.Census
