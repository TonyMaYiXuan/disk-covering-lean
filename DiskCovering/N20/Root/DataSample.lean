module

public import DiskCovering.N20.Root.Data

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N20.Root.Data
meta import DiskCovering.N20.Root.Input
meta import DiskCovering.N20.Root.Inverse.Block000
meta import DiskCovering.N20.Root.Inverse.Block001
meta import DiskCovering.N20.Root.Inverse.Block002
meta import DiskCovering.N20.Root.Inverse.Block003

@[expose] public section

/-! Actual decoder shape and five boundary/interior entries; this performs no
matrix contraction or root-existence check. -/
namespace DiskCovering.N20.Root.Data

def sample : Bool :=
  let rows := inverseNumerators
  rowsWellFormed rows &&
    decide (((rows[0]!)[0]!) = (8763005300247843645353514036669517379923040609071990076238249000987452719070986 : ℤ)) &&
    decide (((rows[0]!)[197]!) = (0 : ℤ)) &&
    decide (((rows[99]!)[99]!) = (131000024127982479359166207086744283819906946548185380860916097164718486157029152 : ℤ)) &&
    decide (((rows[197]!)[0]!) = (-7273283279681662063939163041720326005778729490123609485818945908910171816724097 : ℤ)) &&
    decide (((rows[197]!)[197]!) = (879591856349240134950393285538098939357076366317732637990015477427951079538970 : ℤ))

theorem sample_pass : sample = true := by native_decide

end DiskCovering.N20.Root.Data
