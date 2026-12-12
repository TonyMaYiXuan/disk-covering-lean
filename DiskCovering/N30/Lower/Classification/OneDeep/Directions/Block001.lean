module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block001
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"00C1&2LJ(q5fKm%GB6Pl00001[U3y_lMP$/n#A9=/-r,O,M8j+oxc.(ZTF!/Z;x(]ePvTW/=O$[H[QgEG@8W)MSjNlEQ[0rX$iguZH=08mTzy%1A8=Go7Y.I,l!M4?r*lnpmr11,7zyat&TmsY;kfiW#4ZjI6HXD3)]ofuHFgS/I?M^w^EApyOp)l+f_nM&&^F~CvO:UbAkJITv-2g.rLjrI[,,[YBx*w.+;Gtt.V^QZgmdhb4hqXmrKhlq8@3fPWM*aN6hBrzWBEs]7ty94SmD$zqm[F@X89P,-]!Q*wAx6(h_;2LhXBZZ;A5UHSNU6eYWiowx/Ra&J.F^/8Jds5t826Hq+YyX!~5M^7#:i;N(@1sR1Gx/A;/_l$tNJlwtOj"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block001
