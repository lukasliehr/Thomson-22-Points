import T22.RefSignedTrip32x00
import T22.RefSignedTrip32x01
import T22.RefSignedTrip32x02
import T22.RefSignedTrip32x03
import T22.RefSignedTrip32x04
import T22.RefSignedTrip32x05
import T22.RefSignedTrip32x06

namespace T22.Labelled.Seal

theorem allSigned32 : entry32.Run signed32 0 entry32.count :=
  signed32_0 |>.append signed32_1 |>.append signed32_2 |>.append signed32_3 |>.append signed32_4 |>.append signed32_5 |>.append signed32_6

end T22.Labelled.Seal
