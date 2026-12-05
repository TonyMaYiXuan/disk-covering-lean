module

public import DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.HubPrices.Block002

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior.HubPrices

open Classification CentralPatchBoundary AngularRoles AngularFrame

def rows : Fin 3 → {spec : Spec // ∀ {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (P : NineCore.Actual.Parameters C)
    (_hB : C.boundary.count=15) (m : Map), Domain C D P m spec → HubLengths.Present C D P m → False} := ![
  ⟨Block000.spec, Block000.impossible⟩,
  ⟨Block001.spec, Block001.impossible⟩,
  ⟨Block002.spec, Block002.impossible⟩]

end DiskCovering.N25.B15.NineExterior.HubPrices
