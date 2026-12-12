module

public import DiskCovering.N28.Lower.Classification.ActualCompetitor
public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Original
public import DiskCovering.N28.Lower.B16.OwnerCaps.Actual
public import DiskCovering.N28.Lower.B16.LowDegree.FourFans.Original
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingPorts
public import DiskCovering.N28.Lower.B16.LowDegree.NineCore.Physical
public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Done
public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenDone
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.TenPorts
meta import DiskCovering.N28.Lower.Classification.ActualCompetitor
meta import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Original
meta import DiskCovering.N28.Lower.B16.OwnerCaps.Actual
meta import DiskCovering.N28.Lower.B16.LowDegree.FourFans.Original
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingPorts
meta import DiskCovering.N28.Lower.B16.LowDegree.NineCore.Physical
meta import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Done
meta import DiskCovering.N28.Lower.B16.LowDegree.WideCore.ElevenDone
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.TenPorts

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Classification DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d}

/-- An original connected central block with sixteen boundary owners cannot
have an interior site of degree four or five below the comparison radius. -/
theorem impossible (A : Frame d σ C) (h16 : C.count=16) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (hs : (C.count,A.rim.size,DiskCovering.N28.Lower.Classification.SupportPrice.single A,DiskCovering.N28.Lower.Classification.SupportPrice.multiple A)∈DiskCovering.N28.Lower.Classification.SupportPrice.originalRows)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) : False := by
  by_cases saturated : originalBlock A.root=interiorSites d
  · by_cases ears : Nonempty (OwnerFace d)
    · have maxEar:=DiskCovering.N28.Lower.B16.OwnerCaps.at_most_one hn h16
      have positive:=Fintype.card_pos_iff.mpr ears
      have one : Fintype.card (OwnerFace d)=1:=by omega
      obtain ⟨E⟩:=ears
      obtain ⟨T⟩:=DiskCovering.N28.Lower.Classification.OuterEar.original_reading_any A (Or.inl h16) saturated E one
      exact SingleEar.Ten.excludes T h16 one hs hn hu hp hz hd
    · by_cases four : ∃ j : Fin 8,Nonempty (FourFans.Layout C j)
      · obtain ⟨j,⟨L⟩⟩:=four
        exact FourFans.excludes C A.diagram.normalized hu.le h16 L
      have ho:=not_nonempty_iff.mp ears
      have span:=FourStep.at_most_three A h16 hn ho saturated
      have cutoff : DiskCovering.N28.Lower.Classification.SupportPrice.originalRows.all (fun t=>decide (t.1=16→t.2.1=9 ∨ t.2.1=10 ∨ t.2.1=11))=true:=by native_decide
      rcases (of_decide_eq_true (List.all_eq_true.mp cutoff _ hs)) h16 with nine|ten|eleven
      · exact NineCore.excludes A h16 nine saturated ho span hn hu hp hz hd
      · exact TenSearch.excludes A h16 ten saturated ho span hs hn hu hp hz hd
      · by_cases special : ∃ p : Fin A.rim.size,∀ i : Fin 11,
            A.advance ((DiskCovering.N28.Lower.Classification.AnnularReading.around eleven p false).map i)=ElevenShell.OriginalAnnulus.advance i
        · obtain ⟨p,word⟩:=special
          let S:=DiskCovering.N28.Lower.Classification.AnnularReading.around eleven p false
          exact ElevenShell.RingPorts.exclude_ring A hp hu.le h16 S.map
            (fun i=>by simpa only [Bool.false_eq_true,ite_false,finRotate_apply] using S.step i) word
        exact WideCore.excludes_eleven A h16 eleven ho span hn hu hp hz hd
  · exact Exterior.original A hn h16 hu hs saturated hz hd

theorem actual_excludes {d : Fin 28 → Point} {r : ℝ} (A : ActualCompetitor d r)
    (hp : PrivateWitnesses d r) (h16 : A.diagram.cycle.count=16)
    (small : ∃ z∉unitBoundaryCells d,(neighbors d z).card<6) : False := by
  obtain ⟨F⟩ := A.central le_rfl hp
  obtain ⟨z,hz,hd⟩ := small
  have lower := interior_degree_at_least_four A.normalized hp z hz
  have hs := DiskCovering.N28.Lower.Classification.SupportPrice.survivors F le_rfl (by omega) A.strict A.diagram.normalized
  exact impossible F h16 A.strict A.diagram.normalized hp hs hz (by omega)

end
end DiskCovering.N28.Lower.B16.LowDegree
