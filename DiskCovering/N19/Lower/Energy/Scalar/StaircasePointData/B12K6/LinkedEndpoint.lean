module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.Codec
public import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.Codec
meta import DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows

@[expose] public section

/-! Compact staircase point-row certificates (2 rows). -/
namespace DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.B12K6.LinkedEndpoint.Block000
open DiskCovering.N19.Lower.Energy.Scalar.StaircasePointRows

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨83, r"0RdA(0^Ee32L/TML_WAx00sa:1PDz5p5i&^5p3im=stL@GX3dyuuz0_[9wiJgxZJ&0+P5OO8v6Nnh:/8M3O]I*QMuE!n6Q^z0$PL5ZwQTNFydp(ekOHz;ee?Sb;ms2pyyqJtTuc$7hB@9SB[-SCw9OYXFIQ**LI6SB$,R2tavceUKPH88mpafkG8Wv(%Su1Uwrj*PWA#l^?]V2&(N?TZ[fWkWnOSuR+2YJ?f6S2[qeZKxP%)e#F)To(vj7M$nxsLF(*uAOHXW(]X4RVF4]U1RDrPAni_B0udIi4,1w7f3wmpRIEZ9#H/7JgW3H8wu_W3.3YrHyM#8kml;6j.M:fsoCN@0QPgav1UP5I8Q*LPfqs-ld]z*FtA0h]Lx!RC:7;L=R5P:z1wtJBG&qCE+WEZlATWRsu8Q3E1S$=m9v:b9B09n84.Ho;?T?QRL.xW7#sGkXcu1.S0s#l.out~PMl_?)mxc)lri0u=KpGID9hA.Dgkqs8JQ%/[Y7q*oA:p9~Th/.Jg%&5ns&cG/0R%182MuLv0?)n)vJ;p]0001J"⟩

@[no_expose] def actual : List RowCertificate :=
  DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.Codec.decodeRows payload

theorem actual_check : checkCells .b12k6 .linkedEndpoint ((StaircaseData.B12K6.linkedEndpoint.cells.drop 0)) actual = true := by
  native_decide

end DiskCovering.N19.Lower.Energy.Scalar.StaircasePointData.B12K6.LinkedEndpoint.Block000
