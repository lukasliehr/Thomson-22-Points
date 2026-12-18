import T22.RefSignedTrip53x00
import T22.RefSignedTrip53x01
import T22.RefSignedTrip53x02
import T22.RefSignedTrip53x03
import T22.RefSignedTrip53x04

namespace T22.Labelled.Seal

theorem allSigned53 : entry53.Run signed53 0 entry53.count :=
  signed53_0 |>.append signed53_1 |>.append signed53_2 |>.append signed53_3 |>.append signed53_4

end T22.Labelled.Seal
