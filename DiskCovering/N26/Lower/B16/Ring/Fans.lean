module

public import DiskCovering.N26.Lower.B16.Ring.Central

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Minimality.FullRim
open Uniform.Residual.B16Uniform.Census DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (cut : Fin A.rim.size)

def fanOwner (i : Fin A.rim.size) (k : Fin (A.advance (sector A cut i.val)+1)) : Anchor :=
  (arcOf D hb (firstOwner (D:=D) A cut)).symm (A.ownerAt full (sector A cut i.val) k)

/-- Original OOI faces use the actual consecutive vertices of the open star,
including steps whose outer owners bound an ear. -/
def fanFace (i : Fin A.rim.size) (j : Fin (A.advance (sector A cut i.val))) : Finset Center :=
  Classification.Uniform.triple (fanOwner D A hb full cut i j.castSucc).val
    (fanOwner D A hb full cut i j.succ).val (16+i.val)

def fanFaces : List (Finset Center) :=
  (List.finRange A.rim.size).flatMap fun (i : Fin A.rim.size) =>
    (List.finRange (A.advance (sector A cut i.val))).map (fanFace D A hb full cut i)

theorem fanFace_real (small : A.rim.size≤10) (i : Fin A.rim.size)
    (j : Fin (A.advance (sector A cut i.val))) :
    ∀v∈fanFace D A hb full cut i j, label D A hb cut v∈(A.middleFace (sector A cut i.val) j).val := by
  let s := sector A cut i.val
  let P := A.star s
  let k : Fin (P.length-1) := ⟨j.val+1,by
    have bound : j.val<P.length-3 := j.isLt
    omega⟩
  have shape : (A.middleFace s j).val={A.rim.vertex s,P.vertex (A.slot s j.castSucc),P.vertex (A.slot s j.succ)} :=
    P.face_vertices k
  have atOwner (t : Fin (A.advance s+1)) :
      label D A hb cut (modCenter (fanOwner D A hb full cut i t).val)=P.vertex (A.slot s t) := by
    rw [lab_outer]
    simp only [fanOwner,Equiv.apply_symm_apply]
    exact A.ownerAt_eq full s t
  intro v hv
  simp only [fanFace,Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · rw [atOwner,shape]; simp
  · rw [atOwner,shape]; simp
  · rw [lab_shell D A hb cut small i.val i.isLt,shape]; simp [s]

/-- Every finite subnetwork of the true SSO, SOO and labelled central
triangles retains the original sixteen pins and one consistent map of sites. -/
theorem labelled_full_faces (small : A.rim.size≤10) {fs : List (Finset Center)}
    (subset : ∀f∈fs, f∈centralNet (positions D A hb cut) (centralCode D A hb cut) ++
      fanFaces D A hb full cut) : ∃ T : RealizationOf D fs,T.label=label D A hb cut := by
  obtain ⟨T,lab⟩ := labelled_central D A hb small cut
  refine ⟨⟨T.arc,T.forward,T.label,T.outer,?_⟩,lab⟩
  intro f hf
  rcases List.mem_append.mp (subset f hf) with ordinary|fan
  · exact T.faces f ordinary
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp fan
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
  refine ⟨A.middleFace _ j,?_⟩
  rw [lab]
  exact fanFace_real D A hb full cut small i j

theorem full_face_realization (small : A.rim.size≤10) {fs : List (Finset Center)}
    (subset : ∀f∈fs, f∈centralNet (positions D A hb cut) (centralCode D A hb cut) ++
      fanFaces D A hb full cut) : Nonempty (RealizationOf D fs) := by
  obtain ⟨T,_⟩ := labelled_full_faces D A hb full cut small subset
  exact ⟨T⟩

theorem full_face_metric (small : A.rim.size≤10) (cap : R≤workingUpper) :
    Metric.consistent (centralNet (positions D A hb cut) (centralCode D A hb cut) ++
      fanFaces D A hb full cut)=true := by
  obtain ⟨T⟩ := full_face_realization D A hb full cut small (fun _ h => h)
  exact Metric.actual_consistent T cap

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
