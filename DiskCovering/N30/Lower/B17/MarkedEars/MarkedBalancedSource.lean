module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapExit
public import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareEleven
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapExit
meta import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareEleven
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedBalancedSource
open Rings.RingMesh Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
/-- Every ten-shell, single-ear competitor has a three-step receiver or a cap-free central disk. -/
theorem ten (hk:P.size=10) (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P)
    (ear:ears D=1) (low:∃v∈Q D,(neighbors M.diagram.center v).card≤5) :
    ∃m : Fin 1976,∃p : Whole.Ten.TenContours.Frame,∃w : Code 10,Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w ∧
      ((∃i,advance w i=3) ∨ shellCaps 10 (Unmarked.ZeroTaxAtlas.ten m)=∅):=by
  obtain ⟨m,p,w,A⟩:=Whole.Ten.TenLowMount.physical M P hk three hm hb whole S ear.le low
  refine ⟨m,p,w,A,?_⟩
  by_cases wide : ∃j,advance w j=3
  · exact Or.inl wide
  have small (j) : advance w j≤2:=by
    have fit:advance w j<4:=(w.step j).isLt
    by_contra h;exact wide ⟨j,by omega⟩
  exact Or.inr (Finset.eq_empty_iff_forall_notMem.mpr (fun t tm=>
    Caps.MarkedCapExit.ten M P hm hb whole hk three S ear A small ⟨t,tm⟩))

set_option maxRecDepth 200000 in
private theorem empty_of_masks : ∀m : Fin 664, shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven m)=∅ →
    Bare.MarkedBareEleven.bare (Unmarked.Eleven.ZeroElevenBase.native m)=true:=by native_decide

include hm hb whole in
/-- A real eleven-shell competitor having one ear must have a three-step receiver, regardless of cap count. -/
theorem eleven (hk:P.size=11) (S:Classification.OriginalShape.Shape M P) (ear:ears D=1)
    (low:∃v∈Q D,(neighbors M.diagram.center v).card≤5) :
    ∃(two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Whole.Eleven.ElevenCatalog.Placement)
      (w : Whole.Eleven.ElevenWord.Code) (_lim:p.model.val<664),
      let C:=Whole.Eleven.ElevenCatalog.rebase P a
      Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M C hk two) p ∧ Whole.Eleven.ElevenWord.Synchronized M C hk p whole w ∧
        Whole.Eleven.ElevenWord.DegreeRules p.model w ∧ (∃j,Whole.Eleven.ElevenWord.advance w j=3):=by
  obtain ⟨two,a,p,w,lim,placed,sync,mesh,dg,_,_,_⟩:=Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
  let C:=Whole.Eleven.ElevenCatalog.rebase P a
  let m : Fin 664:=⟨p.model.val,lim⟩
  have SC:Classification.OriginalShape.Shape M C:=Unmarked.Eleven.ZeroElevenBase.shape M P S a
  refine ⟨two,a,p,w,lim,placed,sync,dg,?_⟩
  by_contra off
  have small (z : Fin 11) : Whole.Eleven.ElevenWord.advance w z≤2:=by
    have fit:Whole.Eleven.ElevenWord.advance w z<4:=(w.step z).isLt
    by_contra h;exact off ⟨z,by omega⟩
  have bounds (j : Fin C.size):B18.Planar.B18Actual.RunGeometry.steps M C whole j≤2:=by
    let z:=(Whole.Eleven.ElevenWord.rimOrder hk p).symm j
    have ij:Whole.Eleven.ElevenWord.receiver hk p z=j:=by rw [←Whole.Eleven.ElevenWord.order_apply];exact (Whole.Eleven.ElevenWord.rimOrder hk _).apply_symm_apply j
    exact ij ▸ ((sync.steps z).symm.le.trans (small z))
  by_cases cap:(shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven m)).Nonempty
  · exact Caps.MarkedCapExit.eleven M C hm hb whole hk two SC ear low p lim placed bounds cap
  · have none:shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven m)=∅:=Finset.not_nonempty_iff_eq_empty.mp cap
    have bare:=empty_of_masks m none
    have eq:Unmarked.Eleven.ZeroElevenBase.native m=p.model:=Fin.ext rfl
    rw [eq] at bare
    have bound (z) (dz:z∈deepSites M.diagram.center) := DeepGeometry.DeepEarCeiling.eight M C hm hb whole SC (Or.inr hk) ear dz
    exact Bare.MarkedBareEleven.installed M C hk two hm hb whole bound p lim placed ear bare

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedBalancedSource
