module

public import DiskCovering.N30.Lower.B17.OriginalCases
public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenExit
public import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenWindow
public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenExit
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBare

@[expose] public section
namespace DiskCovering.N30.Lower.B17.RemainingRims
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Rings.RingMesh
open scoped Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

/-- A ten-shell competitor must have no outer ear and an actual receiver of width three.
Every surviving eleven-shell competitor has a width-three receiver in its reindexed original rim. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) :
    ∃P : Data M.diagram.center (originalBlock M.root),Classification.OriginalShape.Shape M P ∧
      ∃whole : originalBlock M.root=Q D,
      (∀i,B18.Planar.B18Actual.RunGeometry.steps M P whole i≤3) ∧
      (∃v∈Q D,(neighbors M.diagram.center v).card≤5) ∧
      ((P.size=10 ∧ (deepSites M.diagram.center).card=3 ∧ ears D=0 ∧
          ∃i,B18.Planar.B18Actual.RunGeometry.steps M P whole i=3) ∨
       (P.size=11 ∧ (deepSites M.diagram.center).card=2 ∧ ears D≤1 ∧
          ∃a i : Fin P.size,B18.Planar.B18Actual.RunGeometry.steps M (Whole.Eleven.ElevenCatalog.rebase P a) whole i=3)):=by
  obtain ⟨P,S,whole,width,branch⟩:=DiskCovering.N30.Lower.B17.OriginalCases.physical M hm hb
  refine ⟨P,S,whole,width,?_⟩
  rcases branch with ⟨hk,three,few,low⟩|⟨hk,two,few,low⟩
  · have no:ears D=0:=by
      by_contra h
      exact MarkedEars.Three.MarkedThreeTenExit.excluded M P hk hm hb whole three S (by omega) low
    obtain ⟨m,p,w,K⟩:=Whole.Ten.TenLowMount.physical M P hk three hm hb whole S few low
    obtain ⟨j,high⟩:=Unmarked.Ten.ZeroTenBalanced.three M P hk three hm hb whole S no K
    exact ⟨low,Or.inl ⟨hk,three,no,_,(K.word.steps j).symm.trans high⟩⟩
  · refine ⟨low,Or.inr ⟨hk,two,few,?_⟩⟩
    by_cases none:ears D=0
    · exact Unmarked.Eleven.ZeroElevenBare.original M P hk hm hb whole S none
    · obtain ⟨_,a,p,w,_,_,H,_,j,high⟩:=MarkedEars.MarkedBalancedSource.eleven M P hm hb whole hk S (by omega) low
      exact ⟨a,Whole.Eleven.ElevenWord.receiver hk p j,(H.steps j).symm.trans high⟩

/-- Entire ten-shell branches, with or without the single outer ear, have been
excluded. The remaining physical rim has eleven shell and two deep sites. -/
theorem eleven_only (hm:M.diagram.m=30) (hb:M.diagram.B=17) :
    ∃P : Data M.diagram.center (originalBlock M.root),Classification.OriginalShape.Shape M P ∧
      ∃whole : originalBlock M.root=Q D,
      (∀i,B18.Planar.B18Actual.RunGeometry.steps M P whole i≤3) ∧
      (∃v∈Q D,(neighbors M.diagram.center v).card≤5) ∧ P.size=11 ∧
      (deepSites M.diagram.center).card=2 ∧ ears D≤1 ∧
      ∃a i : Fin P.size,B18.Planar.B18Actual.RunGeometry.steps M (Whole.Eleven.ElevenCatalog.rebase P a) whole i=3:=by
  obtain ⟨P,S,whole,width,low,ten|eleven⟩:=physical M hm hb
  · obtain ⟨hk,three,none,_⟩:=ten
    obtain ⟨m,p,w,K⟩:=Whole.Ten.TenLowMount.physical M P hk three hm hb whole S (by omega) low
    exact (Unmarked.Ten.ZeroTenExit.excluded M P hk three hm hb whole S none K).elim
  · exact ⟨P,S,whole,width,low,eleven⟩

end
end DiskCovering.N30.Lower.B17.RemainingRims
