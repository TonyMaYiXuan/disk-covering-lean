module

public import DiskCovering.N28.Lower.B18.CaseCover
public import DiskCovering.N28.Lower.B18.K9.Shell.Actual
public import DiskCovering.N28.Lower.B18.AdjacentSixes.Physical
public import DiskCovering.N28.Lower.B18.OneEar.EightExcluded
public import DiskCovering.N28.Lower.B18.OwnerCaps.Actual
public import DiskCovering.N28.Lower.Classification.CaseCover

@[expose] public section

/-! Exclude every original eighteen-owner competitor, with zero, one,
or multiple owner-only faces and with either possible central shell size. -/

namespace DiskCovering.N28.Lower.B18

open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

theorem eighteen_owners : Classification.CaseCover.OwnerExclusion 28 18 := by
  refine exclude_of_nonuniform ?_ ?_
  · intro c r A witness n face
    obtain ⟨G⟩:=A.central le_rfl witness
    obtain ⟨Q,shell⟩:=G.saturated (by omega)
    have hn:=A.diagram.normalized
    let a : Fin A.diagram.cycle.count:=⟨0,A.diagram.cycle.count_pos⟩
    have few:=OwnerCaps.at_most_one n a hn
    have positive:=Fintype.card_pos_iff.mpr face
    have one : Fintype.card (OwnerFace c)=1 := by omega
    obtain ⟨E⟩:=face
    obtain ⟨T⟩:=Classification.OuterEar.original_reading G (Or.inr n) Q E one
    rcases shell with ⟨h8,_⟩|⟨h9,hd⟩
    · exact OneEar.Eight.excludes T n one h8 A.strict hn
    · exact OneEar.Subfan.no_nine T n one h9 hd A.strict hn
  · intro c r A G witness n empty capped triple
    obtain ⟨_,shell⟩:=G.saturated (by omega)
    rcases shell with ⟨h8,_⟩|⟨h9,hd⟩
    · exact AdjacentSixes.Actual.excludes G n h8 empty A.strict A.diagram.normalized witness
    · exact K9.Shell.NineShell.Actual.excluded G h9 n hd empty A.strict A.diagram.normalized witness capped triple

end DiskCovering.N28.Lower.B18
