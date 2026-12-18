import T22.RefSignedTrip41x00
import T22.RefSignedTrip41x01
import T22.RefSignedTrip41x02
import T22.RefSignedTrip41x03
import T22.RefSignedTrip41x04
import T22.RefSignedTrip41x05
import T22.RefSignedTrip41x06
import T22.RefSignedTrip41x07

namespace T22.Labelled.Seal

theorem allSigned41 : entry41.Run signed41 0 entry41.count :=
  signed41_0 |>.append signed41_1 |>.append signed41_2 |>.append signed41_3 |>.append signed41_4 |>.append signed41_5 |>.append signed41_6 |>.append signed41_7

end T22.Labelled.Seal
