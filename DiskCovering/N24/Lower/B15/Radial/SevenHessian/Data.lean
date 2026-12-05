module

public import DiskCovering.N24.Lower.B15.Radial.SevenResponseData
public import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N24.Lower.B15.Radial.SevenResponseData
meta import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N24.B15.Radial.SevenHessian

def physicalCoefficients : CompactData.Payload := ⟨218, "3pav2q 3pav2q 3ol2uw 3nutrf 3r0kyr 3nutrf 3ol2uw 40x41g 40x41g 3ywhxv 3yukck 43262h 3yukck 3ywhxv 6u9yw0j4 arsxpikf 8gl1tpfu 9qrqc47i 9vxv6evm 8es84cl5 b1krgph1 6tkixov2 bvfy8cw7 51y14kbo ccqza5ky 372nxp8j -5fcclhsy bjslv6rs -3otm6ogi cd5uugmh -1ss6yhse cusgl95n 5u2fqd3 cz9lb2aa 23k0fbel cqdbfg5n 3xa7tz0u c54ozqio -cnpw03xy 1m01uz4n -cezsbw3l 3iitbg89 -btedzsef 5deq7a7f -avbj73th 73f6s1wm -9mfm9czw 8liaivzi -859no2kv 9tluiolw 3xa7trbn -c54ozq16 23k0f3pd -cqdbffo4 5u2finv -cz9lb1sr -1ss6yphm -cusgl8o4 -3otm6w5q -cd5uug4y -5fcclpi6 -bjslv6a9 ccqza11i -372nxvh7 bvfy88cr -51y14qkb b1krgkxl -6tkixv3q 9vxv6ac6 -8es84itt 8gl1tkwe -9qrqcag6 6u9yvvzo -arsxpot2 @1o,o -859no6an -9tluihuj -9mfm9gpo -8liaip85 -avbj77j9 -73f6rv58 -btedzw48 -5deq73g1 -cezsbzte -3iitb9gv -cnpw07nr -1m01usd9 @1o,c @30,c @2o,c @1c,c @40,10 @50,c @5c,c"⟩
attribute [irreducible] physicalCoefficients
def sourceWords := physicalCoefficients.decode.getD #[]
theorem source_shape : sourceWords.size=218 := by native_decide

end DiskCovering.N24.B15.Radial.SevenHessian
