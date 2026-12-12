module

public import DiskCovering.N28.Lower.B17.K8.Excluded
public import DiskCovering.N28.Lower.B17.K9.NoEar
public import DiskCovering.N28.Lower.B17.K10.NoEar
public import DiskCovering.N28.Lower.B17.MarkedExclusion
public import DiskCovering.N28.Lower.B17.OneEar.Octagon.Actual
public import DiskCovering.N28.Lower.B17.OneEar.Ten
public import DiskCovering.N28.Lower.B17.Several.EightActual
public import DiskCovering.N28.Lower.B17.Several.NineTerminal
public import DiskCovering.N28.Lower.B17.Several.Ten
public import DiskCovering.N28.Lower.Classification.CaseCover

@[expose] public section

namespace DiskCovering.N28.Lower.B17
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped Classical

/-- The central sector estimate applies before distinguishing exterior ears.
Both site counts below refer to the same original irredundant covering. -/
theorem seventeen_owners : Classification.CaseCover.OwnerExclusion 28 17 := by
  intro d σ D hp hb
  obtain ⟨F⟩ := D.central le_rfl hp
  have hu := D.strict
  have hn := D.diagram.normalized
  have Q := Sectors.saturated (A:=F) hb hn hp
  have sizes : (F.rim.size=8 ∧ (deepSites d).card=3) ∨
      (F.rim.size=9 ∧ (deepSites d).card=2) ∨ (F.rim.size=10 ∧ (deepSites d).card=1) := by
    rcases ActualRoutes.block_types F hb with ⟨_,h⟩|⟨p,_,outside,_⟩
    · exact h
    · have member : p ∈ interiorSites d \ originalBlock F.root := outside.symm ▸ Finset.mem_singleton_self p
      obtain ⟨inside,missing⟩ := Finset.mem_sdiff.mp member
      exact False.elim (missing (Q.symm ▸ inside))
  rcases ActualRoutes.owner_types F hb Q with empty|⟨E,one,⟨T⟩⟩|many
  · have span := UnmarkedSpan.at_most_three F empty hn hb Q
    rcases sizes with ⟨hk,_⟩|⟨hk,_⟩|⟨hk,_⟩
    · exact K8.EightLocal.original F hb hk Q empty hu hn hp
    · exact K9.NineNoEar.excluded F hb hk Q empty hu hn hp span
    · exact K10.TenNoEar.excluded F hb hk empty hu hn hp span
  · rcases sizes with ⟨hk,_⟩|⟨hk,two⟩|⟨hk,_⟩
    · exact OneEar.Octagon.excludes T hb one hk hu hn
    · apply Several.Nine.single_reduction hb hk Q hu hn hp T one
      intro M hM
      obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp two
      exact MarkedBase.no_single_ear F hb hk pair ne hu hn hp E one
    · exact OneEar.no_ten (A:=F) hb hk one hu hn hp
  · rcases sizes with ⟨hk,_⟩|⟨hk,_⟩|⟨hk,_⟩
    · exact Several.Eight.no_eight (A:=F) hb hk Q hu hn many
    · exact Several.Nine.no_nine (A:=F) hb hk Q hu hn hp many
    · exact Several.no_ten (A:=F) hb hk hu hn hp many

end DiskCovering.N28.Lower.B17
