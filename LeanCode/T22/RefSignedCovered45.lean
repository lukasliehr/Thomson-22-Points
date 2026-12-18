import T22.RefSignedTrip45x00
import T22.RefSignedTrip45x01
import T22.RefSignedTrip45x02
import T22.RefSignedTrip45x03
import T22.RefSignedTrip45x04
import T22.RefSignedTrip45x05
import T22.RefSignedTrip45x06
import T22.RefSignedTrip45x07
import T22.RefSignedTrip45x08
import T22.RefSignedTrip45x09
import T22.RefSignedTrip45x10
import T22.RefSignedTrip45x11

namespace T22.Labelled.Seal

theorem allSigned45 : entry45.Run signed45 0 entry45.count :=
  signed45_0 |>.append signed45_1 |>.append signed45_2 |>.append signed45_3 |>.append signed45_4 |>.append signed45_5 |>.append signed45_6 |>.append signed45_7 |>.append signed45_8 |>.append signed45_9 |>.append signed45_10 |>.append signed45_11

end T22.Labelled.Seal
