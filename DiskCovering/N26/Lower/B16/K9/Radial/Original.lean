module

public import DiskCovering.N26.Lower.B16.K9.Radial.Ledger
public import DiskCovering.N26.Lower.B16.K9.Radial.Data
public import DiskCovering.N26.Lower.B16.K9.TwoEars
public import DiskCovering.N26.Lower.B16.K9.Support

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge index)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N26.Lower.Residual.Star
open scoped Classical BigOperators
noncomputable section

theorem actual_sites {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper)
    (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26) (hb : D.B=16)
    (s9 : A.rim.size=9) : C.cycle.length=9 ∧ deepSites D.center={A.root.val} ∧
      Finset.univ.image C.cycle.vertex=shellSites D.center := by
  obtain ⟨e,corr⟩ := Ring.Residual.B16Ring.rim_equiv_labels D A hb cap hm C
  have size : C.cycle.length=A.rim.size := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have n9 := size.trans s9
  obtain ⟨full,single⟩ : originalBlock A.root=interiorSites D.center ∧ deepSites D.center={A.root.val} := by
    rcases Ring.Residual.B16Ring.actual_regimes D A hb cap hm with a|b|c
    · have h := a.1; omega
    · have h := b.1; omega
    · exact ⟨c.2.1,c.2.2.2⟩
  have wall : Finset.univ.image C.cycle.vertex=shellSites D.center := by
    have same : Finset.univ.image C.cycle.vertex=Finset.univ.image A.rim.vertex := by
      ext v
      constructor
      · intro h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨e i,Finset.mem_univ _,(corr i).1⟩
      · intro h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨e.symm i,Finset.mem_univ _,?_⟩
        simpa only [Equiv.apply_symm_apply] using (corr (e.symm i)).1.symm
    rw [same,A.rim.vertex_image,full]
    exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  exact ⟨n9,single,wall⟩

/-- The unique deep site, the entire nine-vertex rim, its true angular
support owners, and every star neighbor belong to the given cover. -/
theorem original {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper)
    (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26) (hb : D.B=16)
    (s9 : A.rim.size=9) (five : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center A.root.val).card≤5)
    (distinct : (used (ownerLabel C)).card=9) : False := by
  obtain ⟨n9,single,wall⟩ := actual_sites D A cap C hm hb s9
  have high := deep_radius D cap single
  have edge_eq : (Ring.Residual.B16Ring.AttachmentCosts.edge:ℝ)=5-1/workingUpper := by
    norm_num [Ring.Residual.B16Ring.AttachmentCosts.edge,DiskCovering.N26.Lower.Residual.Star.Envelope.Q,workingUpper]
  rw [←edge_eq] at high
  obtain ⟨j,hj⟩ := Data.slice (length_nonneg _) high
  exact excludes C (Data.row j) (Data.accepted j) hb n9 single wall five distinct hj

/-- Read the distinct owners directly in the central census numbering. -/
theorem support_card {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper)
    (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9) :
    (Finset.univ.image (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.position A s9 hb)).card=(used (ownerLabel C)).card := by
  obtain ⟨e,owners⟩ := Ring.Residual.B16Ring.rim_equiv D A hb cap hm C
  let g := ((finCongr s9.symm).trans (finRotate A.rim.size).symm).trans e.symm
  have labels (i : DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.Shell) :
      DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.pinMap A s9 hb (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.position A s9 hb i)=ownerLabel C (g i) := by
    simp only [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.position,Equiv.apply_symm_apply]
    have index : e (g i)=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast s9.symm i) :=
      e.apply_symm_apply _
    have h := owners (g i)
    rw [index] at h
    exact h
  let p : Fin 9 → Fin 16 := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.position A s9 hb
  let a : Fin 16 ≃ Fin D.B := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.pinMap A s9 hb
  let q : Fin C.cycle.length → Fin D.B := ownerLabel C
  change (Finset.univ.image p).card=(Finset.univ.image q).card
  have image : (Finset.univ.image p).image a=Finset.univ.image q := by
    rw [Finset.image_image]
    ext o
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨g i,(labels i).symm.trans hi⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := g.surjective j
      exact ⟨i,(labels i).trans hj⟩
  rw [←image,Finset.card_image_of_injective _ a.injective]

/-- No test on a hypothetical angular labeling is needed for this terminal.
Both finset cardinalities are functions of the concrete, positively oriented
original nine-shell chart. -/
theorem chart {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16)
    (s9 : A.rim.size=9) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center)
    (small : (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.spokeIndices (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.neighborMask (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.actualFaces A s9))).card≤5) :
    (Finset.univ.image (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.position A s9 hb)).card≠9 := by
  obtain ⟨C⟩ := original_cycle D cap
  rw [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.actual_degree A s9 ten full] at small
  rw [support_card D A cap C hm hb s9]
  exact original D A cap C hm hb s9 small

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
