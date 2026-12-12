module

public import DiskCovering.N28.Lower.B15.WholePorts

@[expose] public section

namespace DiskCovering.N28.Lower.B15.StrictFrame
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Energy.Area.BandWords
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (F : Frame d σ C)

def competitor (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) : ActualCompetitor d σ :=
  ⟨F.diagram.normalized.covering,hu,⟨hn,by norm_num [upperRadius,upperRadiusQ],C⟩⟩

include F in
theorem small (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) :
    ∃ z∉unitBoundaryCells d,(neighbors d z).card=4 ∨ (neighbors d z).card=5 := by
  obtain ⟨v,hi,hd,_⟩ := (actual_routes (competitor F hu hn) hp h15 F).2.2.1
  exact ⟨v,hi,hd⟩

theorem words (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) : DiskCovering.N28.Lower.B15.WholePorts.Remains F := by
  rcases DiskCovering.N28.Lower.B15.WholePorts.remains (competitor F hu hn) hp h15 F with ⟨r,S,h⟩|⟨r,S,h⟩|⟨r,S,h⟩
  · have eq : 10=F.rim.size := by simpa only [Fintype.card_fin] using Fintype.card_congr S.map
    exact ⟨fun _ => ⟨r,S,h⟩,fun hk => False.elim (by omega),fun hk => False.elim (by omega)⟩
  · have eq : 11=F.rim.size := by simpa only [Fintype.card_fin] using Fintype.card_congr S.map
    exact ⟨fun hk => False.elim (by omega),fun _ => ⟨r,S,h⟩,fun hk => False.elim (by omega)⟩
  · have eq : 12=F.rim.size := by simpa only [Fintype.card_fin] using Fintype.card_congr S.map
    exact ⟨fun hk => False.elim (by omega),fun hk => False.elim (by omega),fun _ => ⟨r,S,h⟩⟩

end
end DiskCovering.N28.Lower.B15.StrictFrame
