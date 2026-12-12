module

public import DiskCovering.N24.Lower.Minimality.B15Area
public import DiskCovering.N24.Lower.B14.ActualLayers
public import DiskCovering.N24.Lower.B15.Radial.SevenExclusion
meta import DiskCovering.N24.Lower.Minimality.B15Area
meta import DiskCovering.N24.Lower.B14.ActualLayers
meta import DiskCovering.N24.Lower.B15.Radial.SevenExclusion

@[expose] public section

namespace DiskCovering.N24.Lower.B15
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14
open scoped BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

structure ActualLayer (C : CentralGeometry D) : Prop where
  full_patch : originalBlock C.root = interiorSites D.center
  shells : C.rim.size=8
  one_deep : (deepSites D.center).card=1
  guards : 6≤(B14.SupportCircle.used D C.rim).card
  signed_gaps : (∑ i,Radial.gap D C.rim i)=1
  eight_coords : ∃ x : Fin C.rim.size → ℝ, (∀ i,0≤x i) ∧
    (∑ i,x i)=1 ∧ ∀ i,Radial.gap D C.rim i=4/25-(7/25)*x i
  faces : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock C.root)).card+C.rim.size=16

/-- Every 24-site competitor in this layer has eight true shell sites. The area proof first
excludes an attachment. The 20-rod energy and the responsibility inequality exclude the remaining seven-shell case. -/
theorem actual_layers (hR : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) :
    ∃ C : CentralGeometry D, ActualLayer D C := by
  have hr := D.rho_lt.le.trans hR
  obtain ⟨C⟩ := original_central_domain_ge D (by omega) hr
  obtain ⟨hdpos,hshell,htotal⟩ := C.counts
  have hl := C.seven
  have hpatch := C.patchRange
  have he := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover C.root C.rootDeep C.allDeep
    (by omega) C.rim
  have no_out : (outerNonowners C).card=0 := by
    by_contra! h
    have size : C.rim.size=7 := by omega
    have faces : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock C.root)).card=7 := by omega
    exact Minimality.B15Area.seven_face_exclusion D ⟨_,C.rim,size,faces,C.winding hr⟩ hR hb
  have hfull : originalBlock C.root=interiorSites D.center := by
    apply Finset.eq_of_subset_of_card_le (originalBlock_subset C.root)
    have part := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at part
    omega
  have hgroup (hk : C.rim.size=8) : 6≤(B14.SupportCircle.used D C.rim).card := by
    by_contra! h
    let t : Fin 6 := ⟨_,h⟩
    have positive : 0<t.val := Finset.card_pos.mpr
      ⟨_,Finset.mem_image.mpr ⟨(⟨0,by omega⟩:Fin C.rim.size),Finset.mem_univ _,rfl⟩⟩
    have table : ∀ g : Fin 6,0<g.val → ∃ i : Fin 68,
        (Minimality.TangentData.SupportPrices.capacityRow i).B=15 ∧
        (Minimality.TangentData.SupportPrices.capacityRow i).shells=8 ∧
        (Minimality.TangentData.SupportPrices.capacityRow i).groups=g.val := by native_decide
    obtain ⟨i,bi,ki,gi⟩ := table t positive
    exact Minimality.OriginalCapacity.excludes D C.rim hr (C.winding hr) i
      (bi.trans hb.symm) (ki.trans hk.symm) gi
  have nine : (originalBlock C.root).card=9 := by
    have hI:=(Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at hI
    rw [hfull]
    omega
  have eight : C.rim.size=8 := by
    by_contra ne
    have seven : C.rim.size=7 := by omega
    exact Radial.seven_excluded D C.rim seven hr hb C.rootDeep C.allDeep (Or.inr nine)
  refine ⟨C,hfull,eight,by omega,hgroup eight,Radial.witness_sum D C.rim hr C.allDeep,
    Radial.eight_simplex D C.rim hr C.allDeep eight,by omega⟩

end
end DiskCovering.N24.Lower.B15
