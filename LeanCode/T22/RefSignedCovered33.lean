import T22.RefSignedTrip33x00
import T22.RefSignedTrip33x01
import T22.RefSignedTrip33x02
import T22.RefSignedTrip33x03
import T22.RefSignedTrip33x04
import T22.RefSignedTrip33x05
import T22.RefSignedTrip33x06
import T22.RefSignedTrip33x07
import T22.RefSignedTrip33x08
import T22.RefSignedTrip33x09

namespace T22.Labelled.Seal

theorem allSigned33 : entry33.Run signed33 0 entry33.count :=
  signed33_0 |>.append signed33_1 |>.append signed33_2 |>.append signed33_3 |>.append signed33_4 |>.append signed33_5 |>.append signed33_6 |>.append signed33_7 |>.append signed33_8 |>.append signed33_9

end T22.Labelled.Seal
