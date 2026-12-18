import T22.LocalCubeOrder
import T22.LocalCubeJoin
import T22.LocalStrongReduced

namespace T22.Strong.Surface
open T22.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem surfaces : Surfaces := by
  intro i hi t ht
  interval_cases i
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree1 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells1
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree4 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells4
  · have he : tree5 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells5
  · have he : tree6 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells6
  · have he : tree7 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells7
  · have he : tree8 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells8
  · have he : tree9 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells9
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree12 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells12
  · have he : tree13 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells13
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree15 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells15
  · have he : tree16 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells16
  · have he : tree17 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells17
  · have he : tree18 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells18
  · have he : tree19 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells19
  · have he : tree20 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells20
  · have he : tree21 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells21
  · have he : tree22 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells22
  · have he : tree23 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells23
  · have he : tree24 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells24
  · have he : tree25 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells25
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree27 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells27
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree29 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells29
  · have he : tree30 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells30
  · have he : tree31 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells31
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree34 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells34
  · have he : tree35 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells35
  · have he : tree36 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells36
  · have he : tree37 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells37
  · have he : tree38 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells38
  · have he : tree39 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells39
  · have he : tree40 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells40
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree42 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells42
  · have he : tree43 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells43
  · have he : tree44 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells44
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree46 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells46
  · have he : tree47 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells47
  · have he : tree48 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells48
  · have he : tree49 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells49
  · have he : tree50 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells50
  · have he : tree51 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells51
  · have he : tree52 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells52
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · cases (show (none : Option Strong.Tree) = some t from ht)
  · have he : tree55 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells55
  · have he : tree56 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells56
  · have he : tree57 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells57
  · have he : tree58 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells58
  · have he : tree59 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells59
  · have he : tree60 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells60
  · have he : tree61 = t := Option.some.inj ht
    rw [←he]
    exact discharge cells61

end T22.Strong.Surface

namespace T22.Strong
theorem Remaining.toInputs (h : Remaining) (tests : ∀ Y : Config, Drawing.Tests Y) : Inputs :=
  h.inputs tests Surface.surfaces
end T22.Strong
