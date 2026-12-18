import T22.RefSignedTrip3x00
import T22.RefSignedTrip3x01
import T22.RefSignedTrip3x02
import T22.RefSignedTrip3x03
import T22.RefSignedTrip3x04
import T22.RefSignedTrip3x05
import T22.RefSignedTrip3x06

namespace T22.Labelled.Seal

theorem allSigned3 : entry3.Run signed3 0 entry3.count :=
  signed3_0 |>.append signed3_1 |>.append signed3_2 |>.append signed3_3 |>.append signed3_4 |>.append signed3_5 |>.append signed3_6

end T22.Labelled.Seal
