module

public import DiskCovering.N23.Lower.Exact.PositiveBasisRootCover

@[expose] public section

/-! Fixed polynomial formulas from the 2026-11-21 five-root shared-patch
verification.  The parameter is the radius of the actual common shallow
point divided by the fixed comparison radius U.  It is not an inverse
radius parameter for the disk-covering problem. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource

open DiskCovering.Exact.Root.PolynomialListCertificate DiskCovering.N23.Lower.Exact.PositiveBasisRootCover

def comparisonScale : ℚ := 1000000000 / 249953777
def price : ℚ := 123 / 100
def lowerEndpoint : ℚ := comparisonScale - 1
def constantPrice : ℚ :=
  2 * (222 / 1000 + 19767 / 100000) - price * (1 - 7 * (804154286 / 10^10))

def cuts : List ℚ :=
  [1000, 1021, 1038, 1052, 1064, 1074, 1083, 1091, 1098, 1104,
   1110, 1116, 1121, 1126, 1131, 1136, 1141, 1146, 1151, 1156,
   1161, 1166, 1171, 1176, 1182, 1188, 1195, 1202, 1210, 1219,
   1229, 1241, 1255, 1272, 1293, 1320, 1357, 1412, 1500].map (fun k => k / 1000)

def variablePolynomial : Poly := [0, 1]

def radialNumerator : Poly :=
  add [comparisonScale^2 - 1] (scale (-1) (power variablePolynomial 2))

def radialDiscriminant : Poly :=
  mul (add [(comparisonScale + 1)^2] (scale (-1) (power variablePolynomial 2)))
    (add (power variablePolynomial 2) [-((comparisonScale - 1)^2)])

def nearPolynomial (s : ℚ) : Poly :=
  let u := scale (1 / 2) (add variablePolynomial [-s])
  let m := add [s] u
  let h := add [1] (scale (-1) (power u 2))
  let j := scale (16 * price^2)
    (mul (power radialNumerator 2) (mul h (power m 2)))
  let k := mul (power variablePolynomial 2) radialDiscriminant
  let v := add [1] (scale s u)
  let a := add (mul j (add (add (power m 2) [-1]) (scale (-1) h)))
    (scale (-1) (mul k (add (power v 2) h)))
  let b := add j (mul k v)
  add (power a 2) (scale (-4) (mul h (power b 2)))

def farPolynomial (s : ℚ) : Poly :=
  let l := add variablePolynomial [-1]
  let delta := mul (add (power (add l [s]) 2) [-9])
    (add [9] (scale (-1) (power (add l [-s]) 2)))
  let e := add (power l 2) [-1]
  let v := mul (power variablePolynomial 2) radialDiscriminant
  let x := scale (16 * price^2)
    (mul (power radialNumerator 2) (mul (power l 2) (mul delta e)))
  let y := mul (power (add (power l 2) [9 - s^2]) 2) (mul v e)
  let z := mul v delta
  add (power (add (add x (scale (-1) y)) (scale (-1) z)) 2)
    (scale (-4) (mul y z))

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource
