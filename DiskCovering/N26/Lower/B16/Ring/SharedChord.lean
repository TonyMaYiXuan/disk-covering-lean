module

public import DiskCovering.N26.Lower.B16.Ring.Available

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open Uniform.Residual.B16Uniform.Census DiskCovering.Geometry.UnitDiskVoronoi Minimality.FullRim DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles

def eightGuards (ps : List Anchor) (i : Fin 8) : Finset Anchor :=
  {ps.getD i.val 0,ps.getD (finRotate 8 i).val 0}

def eightChordsOK (ps : List Anchor) (c : Nat) : Prop :=
  ∀ (f : Uniform.Residual.B16Uniform.Census.Face), c.testBit f.val=true → ∀ i j : Fin 8, i≠j →
    innerIndex i∈Uniform.Residual.B16Uniform.Census.triple f → innerIndex j∈Uniform.Residual.B16Uniform.Census.triple f →
    ∀ a∈eightGuards ps i, a∈eightGuards ps j → finRotate 8 i=j ∨ finRotate 8 j=i

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

private theorem exterior_chord (full : originalBlock A.root=interiorSites D.center)
    {i j : Fin A.rim.size} (ne : i≠j) (o : Fin D.B)
    (oi : VoronoiAdjacent D.center (D.boundary.owner o) (A.rim.vertex i))
    (oj : VoronoiAdjacent D.center (D.boundary.owner o) (A.rim.vertex j))
    (ij : VoronoiAdjacent D.center (A.rim.vertex i) (A.rim.vertex j)) :
    finRotate A.rim.size i=j ∨ finRotate A.rim.size j=i := by
  let p := D.boundary.owner o
  let x := A.rim.vertex i
  let y := A.rim.vertex j
  let f : D.Face := ⟨{p,x,y},DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    D.normalizedCover D.prepared.private_points oi ij oj.symm⟩
  have owner : p∈unitBoundaryCells D.center := D.boundary.owner_boundary _
  have inside (u : Fin A.rim.size) := originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem u)).1
  have fi : x∈f.val := by simp [f]
  have fj : y∈f.val := by simp [f]
  have ext : ¬ f.val⊆originalBlock A.root := fun sub =>
    (mem_interiorSites.mp (originalBlock_subset A.root (sub (by simp [f] : p∈f.val)))) owner
  have ix := Finset.mem_inter.mpr ⟨fi,inside i⟩
  have jx := Finset.mem_inter.mpr ⟨fj,inside j⟩
  rcases A.exterior_cases full f ext with only|⟨t,id⟩|⟨t,u,id⟩
  · exact ((mem_interiorSites.mp (inside i)) (only fi)).elim
  · rw [←id,A.outer_two_shell] at ix jx
    change A.rim.vertex i∈{A.rim.vertex t,A.rim.vertex (finRotate A.rim.size t)} at ix
    change A.rim.vertex j∈{A.rim.vertex t,A.rim.vertex (finRotate A.rim.size t)} at jx
    simp only [Finset.mem_insert,Finset.mem_singleton,A.rim.vertex.injective.eq_iff] at ix jx
    rcases ix with rfl|rfl <;> rcases jx with rfl|rfl <;> simp_all
  · rw [←id,A.middle_one_shell full,Finset.mem_singleton] at ix jx
    exact (ne (A.rim.vertex.injective (ix.trans jx.symm))).elim

private theorem support_incident (u : Fin A.rim.size) {j : Fin A.rim.size}
    (endpt : j=u ∨ j=finRotate A.rim.size u) :
    VoronoiAdjacent D.center (D.boundary.owner (A.supportOwner u)) (A.rim.vertex j) := by
  have ow := D.boundary.owner_boundary (A.supportOwner u)
  have inner := originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem j)).1
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover (A.rim.outsideFace u)
    (fun h => by
      have boundary : A.rim.vertex j∈unitBoundaryCells D.center := h ▸ ow
      exact (mem_interiorSites.mp inner) boundary)
  · rw [A.supportOwner_eq,A.rim.outside_vertices]; simp
  · rw [A.rim.outside_vertices]; rcases endpt with rfl|rfl <;> simp

/-- A true shared supporting owner forces the endpoints of an original shell
chord to be consecutive. This is the shared-support part of the nonuniform
eight-shell core filter in coordinates starting at the selected cut. -/
theorem eight_shared_chords (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (full : originalBlock A.root=interiorSites D.center) :
    eightChordsOK (positions D A hb cut) (centralCode D A hb cut) := by
  let idx := cutIndex (D:=D) A cut s8
  let arc := Uniform.Residual.B16Uniform.Census.arcOf D hb (firstOwner (D:=D) A cut)
  let ps := positions D A hb cut
  let l := label D A hb cut ∘ centerLabel
  have step (i : Fin 8) : idx (finRotate 8 i)=finRotate A.rim.size (idx i) := by
    change rotateAt cut (finCongr s8.symm (finRotate 8 i))=_
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
    rfl
  have pos (i : Fin 8) : arc (ps.getD i.val 0)=
      A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (idx i)) := by
    have inRange : i.val<A.rim.size := by omega
    simp [ps,positions,List.getD,inRange,arc,idx,cutIndex,rotateAt,sector]
  have guard (i : Fin 8) (a : Anchor) (has : a∈eightGuards ps i) :
      VoronoiAdjacent D.center (D.boundary.owner (arc a)) (A.rim.vertex (idx i)) := by
    rcases Finset.mem_insert.mp has with rfl|has
    · rw [pos]
      exact support_incident D A _ (Or.inr (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim _).symm)
    · rw [Finset.mem_singleton.mp has,pos,step]
      change VoronoiAdjacent _ (D.boundary.owner (A.supportOwner ((finRotate _).symm (finRotate _ (idx i))))) _
      rw [Equiv.symm_apply_apply]
      exact support_incident D A _ (Or.inl rfl)
  have shell (i : Fin 8) : l (innerIndex i)=A.rim.vertex (idx i) := by
    change label D A hb cut (centerLabel (innerIndex i))=_
    have e : centerLabel (innerIndex i)=modCenter (16+i.val) := by
      apply Fin.ext
      simp [centerLabel,innerIndex,modCenter,Nat.mod_eq_of_lt (show 16+i.val<26 by omega)]
    rw [e,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  intro f bit i j ne fi fj a hi hj
  have h := (K9.Residual.B16Nine.bit_faces (realFaces (A:=A) l) f).mp bit
  have ft := (Finset.mem_filter.mp h).2
  let t : D.Face := ⟨(Uniform.Residual.B16Uniform.Census.triple f).image l,(Finset.mem_filter.mp ft).1⟩
  have ownI : l (innerIndex i)∈t.val := Finset.mem_image_of_mem l fi
  have ownJ : l (innerIndex j)∈t.val := Finset.mem_image_of_mem l fj
  rw [shell i] at ownI
  rw [shell j] at ownJ
  have adj := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover t
    ((A.rim.vertex.injective.comp idx.injective).ne ne) ownI ownJ
  have out := exterior_chord D A full (idx.injective.ne ne) (arc a) (guard i a hi) (guard j a hj) adj
  exact out.imp (fun h => idx.injective ((step i).trans h)) (fun h => idx.injective ((step j).trans h))

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
