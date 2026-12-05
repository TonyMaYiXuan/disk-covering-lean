module

public import DiskCovering.N11.Root.RootSubstitutionCore
public import DiskCovering.N11.Root.ShapeData
public import DiskCovering.N11.Root.RootSubstitutionGroupsData

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Input values shared by the three fixed substitution identities. -/

namespace DiskCovering.N11.RootSubstitution11

open BoundedPolynomialCircuit

def canonicalCertificateSHA256 : String :=
  "0e46da84eec548d07d7c727a8b70f80c473667ca7fe2c6f87ccb731659673b52"

def commonA : List ℤ := Coefficients.scale 5 shapeXCoeffs
def commonC : List ℤ := Coefficients.scale 81 shapeBCoeffs
def commonD : List ℤ := Coefficients.scale 8505
  (IntervalHorner.derivativeCoeffs inverseRadiusCoeffs)
def actualBase : ℕ := 2^6839

end DiskCovering.N11.RootSubstitution11
