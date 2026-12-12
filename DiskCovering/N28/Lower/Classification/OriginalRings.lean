module

public import DiskCovering.N28.Lower.B15.AnnularFans.BaseRows
public import DiskCovering.N28.Lower.B15.Central10.BaseRows
public import DiskCovering.N28.Lower.B15.Central11.BaseRows
public import DiskCovering.N28.Lower.B15.Central12.BaseRows
public import DiskCovering.N28.Lower.B18.K9.Shell.BaseRows

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OriginalRings
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.Classification.AnnularReading
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem original_15_9 (hb : C.count=15) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {rev : Bool} (S : Reading 9 A.rim.size rev) :
    appendDigits "nine_shell_" (word A S) ∉ B15.AnnularFans.keyGroups.flatten := by
  intro hk
  obtain ⟨B,hB,r,hr,he,_⟩ := B15.AnnularFans.at_key _ hk
  apply DiskCovering.N28.Lower.Classification.AnnularCheck.excluded A S .nine15 hb (by decide) Q ho hn hu B.2 r hr
    (List.forall_iff_forall_mem.mp B15.AnnularFans.BaseRows.checked B hB)
  rw [he,DiskCovering.N28.Lower.Classification.WordKey.encode_prefix,word_length]
  rfl

theorem original_15_10 (hb : C.count=15) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {rev : Bool} (S : Reading 10 A.rim.size rev) :
    appendDigits "" (word A S) ∉ B15.Central10.keyGroups.flatten := by
  intro hk
  obtain ⟨B,hB,r,hr,he,_⟩ := B15.Central10.at_key _ hk
  exact DiskCovering.N28.Lower.Classification.AnnularCheck.excluded A S .b15 hb (by decide) Q ho hn hu B.2 r hr
    (List.forall_iff_forall_mem.mp B15.Central10.BaseRows.checked B hB) he

theorem original_15_11 (hb : C.count=15) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {rev : Bool} (S : Reading 11 A.rim.size rev) :
    appendDigits "" (word A S) ∉ B15.Central11.keyGroups.flatten := by
  intro hk
  obtain ⟨B,hB,r,hr,he,_⟩ := B15.Central11.at_key _ hk
  exact DiskCovering.N28.Lower.Classification.AnnularCheck.excluded A S .b15 hb (by decide) Q ho hn hu B.2 r hr
    (List.forall_iff_forall_mem.mp B15.Central11.BaseRows.checked B hB) he

theorem original_15_12 (hb : C.count=15) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {rev : Bool} (S : Reading 12 A.rim.size rev) :
    appendDigits "" (word A S) ∉ B15.Central12.keyGroups.flatten := by
  intro hk
  obtain ⟨B,hB,r,hr,he,_⟩ := B15.Central12.at_key _ hk
  exact DiskCovering.N28.Lower.Classification.AnnularCheck.excluded A S .b15 hb (by decide) Q ho hn hu B.2 r hr
    (List.forall_iff_forall_mem.mp B15.Central12.BaseRows.checked B hB) he

theorem original_18_9 (hb : C.count=18) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    {rev : Bool} (S : Reading 9 A.rim.size rev) :
    DiskCovering.N28.Lower.Classification.AnnularCheck.key .b18 (appendDigits "" (word A S)) ∉ B18.K9.NineShell.keyGroups.flatten := by
  intro hk
  obtain ⟨B,hB,r,hr,he,_⟩ := B18.K9.NineShell.at_key _ hk
  exact DiskCovering.N28.Lower.Classification.AnnularCheck.excluded A S .b18 hb (by decide) Q ho hn hu B.2 r hr
    (List.forall_iff_forall_mem.mp B18.K9.Shell.NineShell.BaseRows.checked B hB) he

end
end DiskCovering.N28.Lower.Classification.OriginalRings
