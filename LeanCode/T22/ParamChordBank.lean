import T22.ParamChordPilot
import T22.ParamChordGroup0
import T22.ParamChordGroup1
import T22.ParamChordGroup2
import T22.ParamChordGroup3
import T22.RankSpan

/-! Both length bounds on all 45 nonedge domains. -/
namespace T22.Price.Chart.Nonedge

theorem certified {d : ℕ} (hd : 4 ≤ d) (hi : d < 49) : Certified d :=
  have h : Rank.Scalar.span Certified 4 45 :=
    ⟨certified4,
     certified5,
     certified6,
     certified7,
     certified8,
     certified9,
     certified10,
     certified11,
     certified12,
     certified13,
     certified14,
     certified15,
     certified16,
     certified17,
     certified18,
     certified19,
     certified20,
     certified21,
     certified22,
     certified23,
     certified24,
     certified25,
     certified26,
     certified27,
     certified28,
     certified29,
     certified30,
     certified31,
     certified32,
     certified33,
     certified34,
     certified35,
     certified36,
     certified37,
     certified38,
     certified39,
     certified40,
     certified41,
     certified42,
     certified43,
     certified44,
     certified45,
     certified46,
     certified47,
     certified48,trivial⟩
  h.get hd hi

end T22.Price.Chart.Nonedge
#print axioms T22.Price.Chart.Nonedge.certified
