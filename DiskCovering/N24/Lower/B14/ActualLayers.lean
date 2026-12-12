module

public import DiskCovering.N24.Lower.Minimality.OriginalCapacity

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

/-- These are counts of actual sites. Deep vertices are the original non-shell
vertices; outside vertices are original nonowners outside the root block. -/
def outerNonowners {R : ℝ} {D : RadialStrictVoronoiCover 24 R} (C : CentralGeometry D) :
    Finset (Fin D.m) := interiorSites D.center \ originalBlock C.root

theorem CentralGeometry.counts {R : ℝ} {D : RadialStrictVoronoiCover 24 R} (C : CentralGeometry D) :
    0 < (deepSites D.center).card ∧
    C.rim.size + (deepSites D.center).card = (originalBlock C.root).card ∧
    D.B + C.rim.size + (deepSites D.center).card + (outerNonowners C).card = D.m := by
  classical
  have deepEq : originalBlock C.root \ shellSites D.center = deepSites D.center := by
    ext i
    simp only [deepSites,Finset.mem_sdiff]
    exact ⟨fun h => ⟨originalBlock_subset C.root h.1,h.2⟩,
      fun h => ⟨C.allDeep (Finset.mem_sdiff.mpr h),h.2⟩⟩
  have hz : C.root.val ∈ deepSites D.center := Finset.mem_sdiff.mpr ⟨C.root.property,C.rootDeep⟩
  have parts := Finset.card_sdiff_add_card_inter (originalBlock C.root) (shellSites D.center)
  rw [deepEq,←C.rim.size_eq_shell_card] at parts
  have outside := Finset.card_sdiff_add_card_eq_card (originalBlock_subset C.root)
  have allsites := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card = D.m at allsites
  change (outerNonowners C).card + _ = _ at outside
  exact ⟨Finset.card_pos.mpr ⟨_,hz⟩,by omega,by omega⟩

/-- The four B14 cases in the cold receiver, derived for every normalized
physical competitor, including a possible twenty-three-center cover. -/
theorem four_actual_layers {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (hb : D.B=14) (hr : D.rho ≤ comparisonRadius) :
    ∃ C : CentralGeometry D,
      let k := C.rim.size
      let d := (deepSites D.center).card
      let a := (outerNonowners C).card
      (k=8 ∧ d=1 ∧ a=0 ∧ D.m=23) ∨
      (k=8 ∧ d=1 ∧ a=1 ∧ D.m=24) ∨
      (k=8 ∧ d=2 ∧ a=0 ∧ D.m=24) ∨
      (k=9 ∧ d=1 ∧ a=0 ∧ D.m=24) := by
  obtain ⟨C⟩ := original_central_domain D hb hr
  have seven := C.seven
  have bound := C.upper
  have notSeven (he : C.rim.size=7) : False :=
    Minimality.OriginalCapacity.fourteen_no_seven D C.rim hr hb he (C.winding hr)
  have eight : 8 ≤ C.rim.size := by
    by_contra! h
    exact notSeven (by omega)
  obtain ⟨hdeep,hblock,hm⟩ := C.counts
  have budget := D.within_budget
  exact ⟨C,by dsimp; omega⟩

/-- In a no-attachment central layer all ten nonowners lie in the same
original block, as required by the signed-shell budget checker. -/
theorem ten_of_no_attachment {R : ℝ} {D : RadialStrictVoronoiCover 24 R}
    (C : CentralGeometry D) (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0) :
    (originalBlock C.root).card=10 := by
  obtain ⟨_,hq,hn⟩ := C.counts
  omega

end
end DiskCovering.N24.Lower.B14
