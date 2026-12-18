import T22.RefSignedTrip10x00
import T22.RefSignedTrip10x01
import T22.RefSignedTrip10x02
import T22.RefSignedTrip10x03
import T22.RefSignedTrip10x04
import T22.RefSignedTrip10x05
import T22.RefSignedTrip10x06
import T22.RefSignedTrip10x07
import T22.RefSignedTrip10x08
import T22.RefSignedTrip10x09
import T22.RefSignedTrip10x10
import T22.RefSignedTrip10x11
import T22.RefSignedTrip10x12
import T22.RefSignedTrip10x13

namespace T22.Labelled.Seal

theorem allSigned10 : entry10.Run signed10 0 entry10.count :=
  signed10_0 |>.append signed10_1 |>.append signed10_2 |>.append signed10_3 |>.append signed10_4 |>.append signed10_5 |>.append signed10_6 |>.append signed10_7 |>.append signed10_8 |>.append signed10_9 |>.append signed10_10 |>.append signed10_11 |>.append signed10_12 |>.append signed10_13

end T22.Labelled.Seal
