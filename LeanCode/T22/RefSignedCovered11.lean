import T22.RefSignedTrip11x00
import T22.RefSignedTrip11x01
import T22.RefSignedTrip11x02
import T22.RefSignedTrip11x03
import T22.RefSignedTrip11x04
import T22.RefSignedTrip11x05
import T22.RefSignedTrip11x06
import T22.RefSignedTrip11x07
import T22.RefSignedTrip11x08
import T22.RefSignedTrip11x09
import T22.RefSignedTrip11x10
import T22.RefSignedTrip11x11

namespace T22.Labelled.Seal

theorem allSigned11 : entry11.Run signed11 0 entry11.count :=
  signed11_0 |>.append signed11_1 |>.append signed11_2 |>.append signed11_3 |>.append signed11_4 |>.append signed11_5 |>.append signed11_6 |>.append signed11_7 |>.append signed11_8 |>.append signed11_9 |>.append signed11_10 |>.append signed11_11

end T22.Labelled.Seal
