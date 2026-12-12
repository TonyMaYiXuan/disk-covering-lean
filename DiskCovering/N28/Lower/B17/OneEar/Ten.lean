module

public import DiskCovering.N28.Lower.B17.OneEar.Counts

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

/-- One original exterior ear and ten original shell sites. Every marked equality
identifies real original supporters and the matrix spends only the original
twenty oriented faces from the cut ledger. -/
theorem no_ten (h17 : C.count=17) (h10 : A.rim.size=10)
    (one : Fintype.card (OwnerFace d)=1) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) : False:=by
  obtain ⟨Q,_⟩:=K10.TenCarrier.saturated A h17 h10
  obtain ⟨E⟩:=Fintype.card_pos_iff.mp (show 0<Fintype.card (OwnerFace d) by omega)
  obtain ⟨T⟩:=Classification.OuterEar.original_reading A (Or.inl h17) Q E one
  obtain ⟨M,ban⟩:=Core.single h17 h10 hu hn hp one
  obtain ⟨J,join,size,lo,hi⟩:=Core.Runs.joins M T h17 h10 one hu hn
  exact ban ⟨J,Or.inr ⟨lo,hi,size⟩,(by omega),join⟩
end
end DiskCovering.N28.Lower.B17.OneEar
