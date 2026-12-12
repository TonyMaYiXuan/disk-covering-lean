module

public import DiskCovering.N26.Lower.Minimality.CutEndpoint

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.EightOrder
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N26.Lower.Minimality.OwnerCuts
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hb : D.B=15)
  (A : Frame D.center D.rho D.boundary)

def mark (i : Fin A.rim.size) : Fin 15 := finCongr hb (A.supportOwner i)

theorem mark_site (i : Fin A.rim.size) : owner D hb (mark D hb A i)=A.rim.support i := by
  change D.boundary.owner (finCongr hb.symm (finCongr hb (A.supportOwner i)))=_
  simpa using A.supportOwner_eq i

theorem site_interior (i : Fin A.rim.size) : A.rim.vertex i∈interiorSites D.center :=
  originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1

theorem cut_at (i : Fin A.rim.size) :
    Cut D hb (mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) (mark D hb A i) (A.rim.vertex i) := by
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i
  have pn : finRotate A.rim.size p=i := (finRotate _).apply_symm_apply _
  have edge (f : D.Face) {x y} (xy : x≠y) (hx : x∈f.val) (hy : y∈f.val) : VoronoiAdjacent D.center x y :=
    ⟨xy,f.witness,f.witness_mem D.normalizedCover.no_three_collinear x hx,
      f.witness_mem D.normalizedCover.no_three_collinear y hy⟩
  have off (j) : A.rim.vertex i≠A.rim.support j := fun h =>
    mem_interiorSites.mp (site_interior D A i) (h.symm ▸ A.rim.support_outer j)
  constructor
  · rw [mark_site]
    apply edge (A.rim.outsideFace p) (off p).symm
    · rw [A.rim.outside_vertices]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [A.rim.outside_vertices,pn]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rw [mark_site]
    exact edge (A.rim.outsideFace i) (off i) (by rw [A.rim.outside_vertices]; simp)
      (by rw [A.rim.outside_vertices]; simp)

/-- The arc of original owners between successive supports contains no
third supporting mark, even through a nonsaturated original annulus. -/
theorem no_other_label (i j : Fin A.rim.size)
    (diff : mark D hb A j≠mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) :
    ¬before (mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) (mark D hb A i) (mark D hb A j) := by
  by_cases eq : mark D hb A j=mark D hb A i
  · rw [eq]; exact lt_irrefl _
  let P := cut_at D hb A i
  have initial : P.coeff (A.rim.outsideFace i)=0 := by
    apply P.incoming_side_zero (site_interior D A i)
    rw [mark_site]
    have e := A.rim.outside_edge i
    apply (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _) e ?_ ?_ ?_).1
    · rw [positiveTriangle_vertices,A.rim.outside_vertices]; simp
    · intro he
      exact mem_interiorSites.mp (site_interior D A _) (he ▸ A.rim.support_outer i)
    · intro he
      exact mem_interiorSites.mp (site_interior D A _) (he ▸ A.rim.support_outer i)
  have walk (k : ℕ) (hk : k<A.rim.size) : P.coeff (A.rim.outsideFace ((finRotate A.rim.size)^[k] i))=0 := by
    induction k with
    | zero => exact initial
    | succ k ih =>
      let u := (finRotate A.rim.size)^[k] i
      let v := finRotate A.rim.size u
      have vn : v≠i := by
        intro h
        have eq : rotateAt i (⟨k+1,hk⟩ : Fin A.rim.size)=rotateAt i (⟨0,by omega⟩ : Fin A.rim.size) := by
          simpa only [rotateAt,Function.iterate_succ_apply',Function.iterate_zero_apply] using h
        have hv := congrArg Fin.val ((rotateAt_bijective i).injective eq)
        change k+1=0 at hv
        omega
      rw [Function.iterate_succ_apply']
      exact incident_faces_zero_of_one_zero D.normalizedCover P.coeff (A.rim.vertex v)
        (P.neutral (site_interior D A v) (A.rim.vertex.injective.ne vn)) (A.rim.outsideFace u)
        (by rw [A.rim.outside_vertices]; simp [v]) (ih (by omega)) (A.rim.outsideFace v)
        (by rw [A.rim.outside_vertices]; simp)
  obtain ⟨k,hk⟩ := (rotateAt_bijective i).surjective j
  have cold : P.coeff (A.rim.outsideFace j)=0 := hk ▸ walk k.val k.isLt
  have bit := P.at_owner (site_interior D A i) diff eq (A.rim.outsideFace j)
    (by rw [mark_site,A.rim.outside_vertices]; simp)
  intro inside
  rw [ite_eq_left inside,cold] at bit
  norm_num at bit

theorem no_mark (hR : R≤workingUpper) (hm : D.m=26) (h8 : A.rim.size=8)
    (i j : Fin A.rim.size) (diff : j≠DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) :
    ¬before (mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) (mark D hb A i) (mark D hb A j) := by
  obtain ⟨X⟩ := DiskCovering.N26.Lower.Classification.original_cycle D hR
  have inj : Function.Injective (mark D hb A) := (finCongr hb).injective.comp
    (DiskCovering.N26.Lower.Minimality.EightSupport.support_injective D hR hm hb A X h8)
  exact no_other_label D hb A i j (inj.ne diff)

end
end DiskCovering.N26.Lower.Minimality.EightOrder
