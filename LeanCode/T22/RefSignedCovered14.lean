import T22.RefSignedTrip14x00
import T22.RefSignedTrip14x01
import T22.RefSignedTrip14x02
import T22.RefSignedTrip14x03
import T22.RefSignedTrip14x04
import T22.RefSignedTrip14x05
import T22.RefSignedTrip14x06
import T22.RefSignedTrip14x07
import T22.RefSignedTrip14x08
import T22.RefSignedTrip14x09

namespace T22.Labelled.Seal

theorem allSigned14 : entry14.Run signed14 0 entry14.count :=
  signed14_0 |>.append signed14_1 |>.append signed14_2 |>.append signed14_3 |>.append signed14_4 |>.append signed14_5 |>.append signed14_6 |>.append signed14_7 |>.append signed14_8 |>.append signed14_9

end T22.Labelled.Seal
