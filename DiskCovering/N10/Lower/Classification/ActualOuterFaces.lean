module

public import DiskCovering.N10.Lower.Classification.LowerPreparation
public import DiskCovering.N10.Lower.Classification.BoundaryNeighborObstruction
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence

@[expose] public section

/-!
The complete actual outer-face family on nine owners.

The ordered boundary labels and real cuts are reindexed from the actual
BoundaryCycle, with radians/turns and the parameter seam explicitly bound.
All actual three-owner faces supported on those labels are retained. The
common-point arc obstruction proves locality; the genuine boundary switch
and complete Voronoi face incidence theorem prove boundary-edge uniqueness.
The finite ear classifier therefore applies to the complete actual family,
not to a selected collection of candidate ears.
-/

namespace DiskCovering.N10.Lower.Classification.ActualOuterFaces
open Root (radius radius_coarse_bounds)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open DiskCovering.N10.Lower.Classification.OuterFaceClassification

noncomputable section

def cycleIndex {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (i : Fin 9) : Fin C.count :=
  ⟨i.val,by omega⟩

def cutIndex {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (i : Fin 10) : Fin (C.count+1) :=
  ⟨i.val,by omega⟩

def outerLabel {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (i : Fin 9) : Fin 10 :=
  C.owner (cycleIndex C hcount i)

def outerCenters {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) : Fin 9 → Point :=
  fun i => centers (outerLabel C hcount i)

def boundaryCuts {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (i : Fin 10) : ℝ :=
  2*Real.pi*C.turns (cutIndex C hcount i)

theorem outerLabel_injective {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) :
    Function.Injective (outerLabel C hcount) := by
  intro i j heq
  have heq' := C.owner_injective heq
  apply Fin.ext
  have hval : (cycleIndex C hcount i).val = (cycleIndex C hcount j).val :=
    congrArg Fin.val heq'
  simpa only [cycleIndex] using hval

theorem outerLabel_range {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (j : Fin 10) :
    j∈unitBoundaryCells centers ↔ ∃ i : Fin 9, outerLabel C hcount i=j := by
  constructor
  · intro hj
    obtain ⟨i,hi⟩ := (C.owner_range j).1 hj
    refine ⟨⟨i.val,by omega⟩,?_⟩
    have hidx : cycleIndex C hcount ⟨i.val,by omega⟩=i := by apply Fin.ext; rfl
    simpa only [outerLabel,hidx] using hi
  · rintro ⟨i,rfl⟩
    exact C.owner_boundary _

theorem cycleIndex_next {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (i : Fin 9) :
    cycleIndex C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i)=C.next (cycleIndex C hcount i) := by
  apply Fin.ext
  change (i.val+1)%9=(i.val+1)%C.count
  rw [hcount]

theorem outerLabel_next {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (i : Fin 9) :
    outerLabel C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i)=
      C.owner (C.next (cycleIndex C hcount i)) := by
  unfold outerLabel
  rw [cycleIndex_next]

theorem actual_pair_close {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) (i j : Fin 9) {p : Point}
    (hpi : sqDist p (centers (outerLabel C hcount i))≤radius^2)
    (hpj : sqDist p (centers (outerLabel C hcount j))≤radius^2) :
    cyclicDistance i j≤2 := by
  have hmono : Monotone (boundaryCuts C hcount) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left
    · apply C.turns_strict.monotone
      exact hab
    · positivity
  have hperiod : boundaryCuts C hcount (Fin.last 9)=boundaryCuts C hcount 0+2*Real.pi := by
    have hlast : cutIndex C hcount (Fin.last 9)=Fin.last C.count := by
      apply Fin.ext
      change 9 = C.count
      exact hcount.symm
    have hzero : cutIndex C hcount 0=⟨0,by omega⟩ := by apply Fin.ext; rfl
    have hturn : C.turns (cutIndex C hcount (Fin.last 9)) =
        C.turns (cutIndex C hcount 0) + 1 := by
      rw [hlast,hzero,C.period]
    change 2*Real.pi*C.turns (cutIndex C hcount (Fin.last 9)) =
      2*Real.pi*C.turns (cutIndex C hcount 0) + 2*Real.pi
    rw [hturn]
    ring
  have hgap : ∀ i : Fin 9,
      boundaryCuts C hcount i.succ-boundaryCuts C hcount i.castSucc≤2*Real.arcsin radius := by
    intro i
    have hg := C.halfArc_le_arcsin h radius_coarse_bounds.2 (cycleIndex C hcount i)
    dsimp [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] at hg
    change 2*Real.pi*C.turns (cycleIndex C hcount i).succ-
      2*Real.pi*C.turns (cycleIndex C hcount i).castSucc≤2*Real.arcsin radius
    nlinarith
  have hleft : ∀ i : Fin 9,
      sqDist (unitPoint (boundaryCuts C hcount i.castSucc)) (outerCenters C hcount i)≤radius^2 := by
    intro i
    dsimp [boundaryCuts,outerCenters,outerLabel]
    rw [unitPoint_two_pi_turn]
    exact cell_distance_le h.covering (C.arc_endpoints (cycleIndex C hcount i)).1
  have hright : ∀ i : Fin 9,
      sqDist (unitPoint (boundaryCuts C hcount i.succ)) (outerCenters C hcount i)≤radius^2 := by
    intro i
    dsimp [boundaryCuts,outerCenters,outerLabel]
    rw [unitPoint_two_pi_turn]
    exact cell_distance_le h.covering (C.arc_endpoints (cycleIndex C hcount i)).2
  have hbudget : Real.arcsin (2*radius)+5*Real.arcsin radius<Real.pi := by
    have hg := DiskCovering.N10.Lower.Classification.ScalarGates.eight_outer_no_triple
    dsimp [DiskCovering.N10.Lower.Classification.ScalarGates.a,DiskCovering.N10.Lower.Classification.ScalarGates.b] at hg
    linarith
  exact DiskCovering.N10.Lower.Classification.BoundaryNeighborObstruction.common_point_implies_cyclicDistance_le_two
    (outerCenters C hcount) (boundaryCuts C hcount) h.covering.1 radius_coarse_bounds.2
    hmono hperiod hgap hleft hright hbudget i j hpi hpj

/-- Every subset of the nine true boundary labels whose image is an actual
Voronoi face. This definition retains the full extracted face family. -/
def outerFaces {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) : Finset (Finset (Fin 9)) := by
  classical
  exact (Finset.univ : Finset (Fin 9)).powerset.filter
    (fun face => face.image (outerLabel C hcount)∈voronoiFaces centers)

theorem mem_outerFaces {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (face : Finset (Fin 9)) :
    face∈outerFaces C hcount ↔ face.image (outerLabel C hcount)∈voronoiFaces centers := by
  classical
  simp [outerFaces]

theorem complete_actual_outer_family {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9) (actual : Finset (Fin 10)) :
    (actual∈voronoiFaces centers ∧ actual⊆unitBoundaryCells centers) ↔
      ∃ face∈outerFaces C hcount, face.image (outerLabel C hcount)=actual := by
  classical
  constructor
  · rintro ⟨hactual,houter⟩
    let face := (Finset.univ : Finset (Fin 9)).filter
      (fun i => outerLabel C hcount i∈actual)
    have himage : face.image (outerLabel C hcount)=actual := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
        have himem : outerLabel C hcount i∈actual := by simpa [face] using hi
        simpa only [hij] using himem
      · intro hj
        obtain ⟨i,hi⟩ := (outerLabel_range C hcount j).1 (houter hj)
        apply Finset.mem_image.mpr
        exact ⟨i,by simp [face,hi,hj],hi⟩
    refine ⟨face,(mem_outerFaces C hcount face).2 ?_,himage⟩
    simpa only [himage] using hactual
  · rintro ⟨face,hface,himage⟩
    refine ⟨?_,?_⟩
    · rw [← himage]
      exact (mem_outerFaces C hcount face).1 hface
    · intro j hj
      rw [← himage] at hj
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      exact (outerLabel_range C hcount j).2 ⟨i,hi⟩

theorem actual_outer_faces_geometry {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) : FamilyGeometry (outerFaces C hcount) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro face hf
    have hactual := (mem_outerFaces C hcount face).1 hf
    have hcard := ((mem_voronoiFaces_iff centers _).1 hactual).1
    rwa [Finset.card_image_of_injective _ (outerLabel_injective C hcount)] at hcard
  · intro face hf i hi j hj
    have hactual := (mem_outerFaces C hcount face).1 hf
    obtain ⟨p,hp⟩ := ((mem_voronoiFaces_iff centers _).1 hactual).2
    apply actual_pair_close C hcount h i j
    · exact cell_distance_le h.covering
        (hp _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    · exact cell_distance_le h.covering
        (hp _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
  · intro i face hf other ho hface hother
    let F : VoronoiFace centers :=
      ⟨face.image (outerLabel C hcount),(mem_outerFaces C hcount face).1 hf⟩
    let G : VoronoiFace centers :=
      ⟨other.image (outerLabel C hcount),(mem_outerFaces C hcount other).1 ho⟩
    have hiF : outerLabel C hcount i∈F.val :=
      Finset.mem_image.mpr ⟨i,hface (by simp [boundaryEdge]),rfl⟩
    have hnF : outerLabel C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i)∈F.val :=
      Finset.mem_image.mpr ⟨DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i,hface (by simp [boundaryEdge]),rfl⟩
    have hiG : outerLabel C hcount i∈G.val :=
      Finset.mem_image.mpr ⟨i,hother (by simp [boundaryEdge]),rfl⟩
    have hnG : outerLabel C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i)∈G.val :=
      Finset.mem_image.mpr ⟨DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i,hother (by simp [boundaryEdge]),rfl⟩
    have hlabelsNe : outerLabel C hcount i≠outerLabel C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i) :=
      (outerLabel_injective C hcount).ne (Ne.symm (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next_ne_self i))
    have hqi : VoronoiCell centers (outerLabel C hcount i) (C.switch (cycleIndex C hcount i)) :=
      (C.switch_cells (cycleIndex C hcount i)).1
    have hqnext : VoronoiCell centers (outerLabel C hcount (DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i))
        (C.switch (cycleIndex C hcount i)) := by
      rw [outerLabel_next]
      exact (C.switch_cells (cycleIndex C hcount i)).2
    have hFG := boundary_pair_face_unique h hlabelsNe
      (C.switch_unit (cycleIndex C hcount i)) hqi hqnext F G hiF hnF hiG hnG
    have himage : face.image (outerLabel C hcount)=other.image (outerLabel C hcount) :=
      congrArg Subtype.val hFG
    ext j
    have hmem (s : Finset (Fin 9)) :
        j∈s ↔ outerLabel C hcount j∈s.image (outerLabel C hcount) := by
      constructor
      · intro hj
        exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
      · intro hj
        obtain ⟨k,hk,hkj⟩ := Finset.mem_image.mp hj
        have heq := outerLabel_injective C hcount hkj
        simpa only [heq] using hk
    rw [hmem face,himage,← hmem other]

theorem actual_outer_faces_classified {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) :
    outerFaces C hcount=(earMiddles (outerFaces C hcount)).image earTriangle ∧
    (∀ i∈earMiddles (outerFaces C hcount),
      DiskCovering.N10.Lower.Classification.OuterFaceClassification.next i∉earMiddles (outerFaces C hcount)) ∧
    (outerFaces C hcount).card≤4 := by
  have G := actual_outer_faces_geometry C hcount h
  exact ⟨faces_eq_image_earMiddles G,earMiddles_no_adjacent G,outer_face_count_le_four G⟩

/-- In the zero-ear branch it is the actual Voronoi condition that follows.
No assertion about all physical triple intersections is made or needed. -/
theorem empty_outer_faces_no_voronoi_triple {centers : Fin 10 → Point}
    (C : BoundaryCycle centers) (hcount : C.count=9)
    (h : NormalizedCover centers radius) (central : Fin 10)
    (hlabels : ∀ i, i∈unitBoundaryCells centers ↔ i≠central)
    (hempty : outerFaces C hcount=∅) :
    NoVoronoiTripleAwayFrom centers central := by
  intro i j k hij hjk hik hic hjc hkc p hp
  obtain ⟨f,hval,_⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
    hij hjk hik hp.1 hp.2.1 hp.2.2
  have hsubset : f.val⊆unitBoundaryCells centers := by
    rw [hval]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hxi | hxj | hxk
    · rw [hxi]
      exact (hlabels i).2 hic
    · rw [hxj]
      exact (hlabels j).2 hjc
    · rw [hxk]
      exact (hlabels k).2 hkc
  obtain ⟨face,hface,_⟩ := (complete_actual_outer_family C hcount f.val).1 ⟨f.prop,hsubset⟩
  simp [hempty] at hface

end
end DiskCovering.N10.Lower.Classification.ActualOuterFaces
