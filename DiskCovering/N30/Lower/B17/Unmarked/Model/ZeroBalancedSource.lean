module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenCaps
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCaps

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBalancedSource
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm in
/-- The remaining ten-shell zero-ear competitor has its original row installation and
either a three-step shell or a central disk without a pure-shell face. -/
theorem ten (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
    (S : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (low : ∃v∈Q D,(neighbors M.diagram.center v).card≤5) :
    ∃m : Fin 1976,∃p : Whole.Ten.TenContours.Frame,∃w : Rings.RingMesh.Code 10,
      Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w ∧
      ((∃i,3≤Rings.RingMesh.advance w i) ∨ shellCaps 10 (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.ten m)=∅):=by
  obtain ⟨m,p,w,T⟩:=Whole.Ten.TenLowMount.physical M P hk three hm hb whole S (by omega) low
  refine ⟨m,p,w,T,?_⟩
  by_cases wide : ∃i,3≤Rings.RingMesh.advance w i
  · exact Or.inl wide
  refine Or.inr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro f present
  have narrow (i) : Rings.RingMesh.advance w i≤2:=by
    by_contra h
    exact wide ⟨i,by omega⟩
  exact Ten.ZeroTenCaps.excluded M P hk three hm hb whole S none T narrow ⟨f,present⟩

include hm in
/-- The same alternative at eleven shells retains the common physical frame, the exact
owner word, its degrees, and all original incidence constraints used by later prices. -/
theorem eleven (hk : P.size=11) (S : Classification.OriginalShape.Shape M P) (none : ears D=0) :
    ∃(two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Whole.Eleven.ElevenCatalog.Placement)
      (w : Whole.Eleven.ElevenWord.Code) (lim : p.model.val<664),
      let C:=Whole.Eleven.ElevenCatalog.rebase P a
      Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M C hk two) p ∧
      Whole.Eleven.ElevenWord.Synchronized M C hk p whole w ∧ Whole.Eleven.ElevenWord.Mesh M C hk hb p w ∧
      Whole.Eleven.ElevenWord.DegreeRules p.model w ∧ (∃v,Whole.Eleven.ElevenWord.degree p.model w v≤5) ∧
      ((∃i,3≤Whole.Eleven.ElevenWord.advance w i) ∨ shellCaps 11 (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)=∅):=by
  obtain ⟨two,a,p,w,lim,place,sync,mesh,d,l,_⟩:=Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
  refine ⟨two,a,p,w,lim,place,sync,mesh,d,l,?_⟩
  by_cases wide : ∃i,3≤Whole.Eleven.ElevenWord.advance w i
  · exact Or.inl wide
  refine Or.inr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro f mem
  have narrow (i) : Whole.Eleven.ElevenWord.advance w i≤2:=by
    by_contra h
    exact wide ⟨i,by omega⟩
  exact Eleven.ZeroElevenCaps.excluded M (Whole.Eleven.ElevenCatalog.rebase P a) hk two hm hb whole
    (Eleven.ZeroElevenBase.shape M P S a) none p lim place w sync d l narrow ⟨f,mem⟩

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBalancedSource
