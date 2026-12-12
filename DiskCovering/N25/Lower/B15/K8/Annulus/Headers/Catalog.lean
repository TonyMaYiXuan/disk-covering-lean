module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block000
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block001
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block002
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block003
public import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block004
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block000
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block001
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block002
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block003
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Headers.Block004

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Headers.EightAnnulus

open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport

def entries : Array Certified := ([
  certify Block000.rows Block000.actual_check,
  certify Block001.rows Block001.actual_check,
  certify Block002.rows Block002.actual_check,
  certify Block003.rows Block003.actual_check,
  certify Block004.rows Block004.actual_check] : List (List Certified)).flatten.toArray

theorem count : entries.size=180 := by native_decide

def bank (k : Fin 180) : Certified := entries[k.val]'(count.symm ▸ k.isLt)

end DiskCovering.N25.Lower.B15.K8.Annulus.Headers.EightAnnulus
