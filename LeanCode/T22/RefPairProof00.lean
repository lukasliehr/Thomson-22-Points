import T22.RefUnordered

namespace T22.Labelled.Unordered
set_option maxRecDepth 65536
set_option maxHeartbeats 300000000

theorem pairs00 : ∀ j : Label, 0 < j → Kronecker.pairPass 0 j = true := by decide +kernel

end T22.Labelled.Unordered
