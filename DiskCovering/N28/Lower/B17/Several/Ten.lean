module

public import DiskCovering.N28.Lower.B17.Several.Residual
public import DiskCovering.N28.Lower.B17.OneEar.TenCases

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
theorem no_ten (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) (many : 2≤Fintype.card (OwnerFace d)) : False:=by
  obtain ⟨Q,D⟩:=K10.TenCarrier.saturated A h17 h10
  have hz:A.root.val∈deepSites d:=by rw [D];simp
  obtain ⟨one,two⟩:=degree (A:=A) h17 hu hn many hp hz
  exact OneEar.Core.double h17 h10 hu hn hp ⟨by omega,by omega⟩ (twenty h17 Q hn many)

end
end DiskCovering.N28.Lower.B17.Several
