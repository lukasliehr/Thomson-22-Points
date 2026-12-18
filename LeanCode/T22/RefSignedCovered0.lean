import T22.RefSignedTrip0x00
import T22.RefSignedTrip0x01
import T22.RefSignedTrip0x02
import T22.RefSignedTrip0x03
import T22.RefSignedTrip0x04
import T22.RefSignedTrip0x05
import T22.RefSignedTrip0x06

namespace T22.Labelled.Seal

theorem allSigned0 : entry0.Run signed0 0 entry0.count :=
  signed0_0 |>.append signed0_1 |>.append signed0_2 |>.append signed0_3 |>.append signed0_4 |>.append signed0_5 |>.append signed0_6

end T22.Labelled.Seal
