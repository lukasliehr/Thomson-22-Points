import T22.TwoWave
import T22.ForcePlainCode

noncomputable section
namespace T22.Two
def fee435 : List ℤ := [-40537305258817, 407349609433, -250180202156, 17795238142, 385253013]
def fee475 : List ℤ := [-29802974960349, 993936811312, -397201683106, 9315636184, 557199362]
def fee515 : List ℤ := [-39371076108890, 2369476854634, -535467122529, 1972296484, 419405472]

def feePoly (w : Witness) : List ℤ :=
  if w.endpoint = 435 then fee435 else if w.endpoint = 475 then fee475 else fee515
end T22.Two
