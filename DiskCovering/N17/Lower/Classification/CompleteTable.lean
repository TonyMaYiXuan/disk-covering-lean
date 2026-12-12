module

public import DiskCovering.N17.Lower.Classification.BareFanBounds
meta import DiskCovering.N17.Lower.Classification.BareFanBounds
public import DiskCovering.N17.Lower.Classification.B12ActualTable
meta import DiskCovering.N17.Lower.Classification.B12ActualTable
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence
meta import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence

@[expose] public section

/-! Complete same-cover label transport, including every original face.

A table is not allowed to replace physical centers, merge them, or supply
independent face witnesses. ActualTable already constructs the seventeen
center permutation and exact three-vertex face identities. Here the actual
Euler/incidence count proves that an injective table of 32-B triangular
faces contains ALL original faces. The two finite gates cover the whole
B12 physical domain and the geometrically proved necessary bare domain.
No condition is added to an arbitrary competing covering.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open DiskCovering.N17.Lower.Classification.DirectCertificate

/-- This gate concerns finite face labels only. Its soundness obtains the
real face count from the SAME actual cover's boundary and Euler theorem. -/
def tableShapeCheck (b : ℕ) (rows : List (List ℕ)) : Bool :=
  decide (rows.length + b + 2 = 34) &&
  rows.all (fun row => decide (row.toFinset.card = 3)) &&
  decide ((rows.map List.toFinset).Nodup)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem b12_tables_complete_shape :
    ExpandedDomain.physicalDomain.all (fun p =>
      tableShapeCheck 12 ((fullFaces p).map faceVertices)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bare_tables_complete_shape :
    BareRoles.reducedDomain.all (fun p => tableShapeCheck p.b (BareRoles.faces p)) = true := by
  native_decide

/-- A duplicated face is rejected even when the claimed face count is
correct. The gate does not permit compensating for a missing face by a
second occurrence of another one. -/
theorem duplicate_face_rejected :
    tableShapeCheck 30 [[0,1,2],[0,1,2]] = false := by native_decide

noncomputable section
open scoped Classical

namespace PreparedCover
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem actual_face_card : Fintype.card G.Face + G.boundary.count + 2 = 34 := by
  rw [show Fintype.card G.Face = (voronoiFaces G.centers).card from
    actualLink_face_card G.centers]
  exact (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_count G.boundary) G.normalized G.radius_lt_half

namespace ActualTable
open DiskCovering.Geometry.Basic (length)

variable {G} {rows : List (List ℕ)} (T : G.ActualTable rows)

/-- A finite checked shape upgrades exact face membership to a bijection
onto the actual cover's entire face set. This is NOT an assumed
classification completeness field. -/
theorem complete_of_shape (hshape : tableShapeCheck G.boundary.count rows = true) :
    Function.Bijective T.face := by
  classical
  have hcount : rows.length + G.boundary.count + 2 = 34 := by
    simp only [tableShapeCheck,Bool.and_eq_true,decide_eq_true_eq] at hshape
    tauto
  have htri : ∀ h : Fin rows.length,(rows[h]).toFinset.card = 3 := by
    intro h
    have hall : rows.all (fun row => decide (row.toFinset.card=3))=true := by
      simp only [tableShapeCheck,Bool.and_eq_true,decide_eq_true_eq] at hshape
      tauto
    exact of_decide_eq_true (List.all_eq_true.mp hall (rows[h]) (List.getElem_mem h.isLt))
  have hnd : (rows.map List.toFinset).Nodup := by
    simp only [tableShapeCheck,Bool.and_eq_true,decide_eq_true_eq] at hshape
    tauto
  have hinj : Function.Injective T.face := by
    intro i j he
    have hp : T.originalFaceLabels i = T.originalFaceLabels j := by
      unfold originalFaceLabels
      rw [he]
    rw [T.face_labels_exact i (htri i),T.face_labels_exact j (htri j)] at hp
    let is : Fin (rows.map List.toFinset).length := ⟨i.val,by simp⟩
    let js : Fin (rows.map List.toFinset).length := ⟨j.val,by simp⟩
    have hh : (rows.map List.toFinset).get is = (rows.map List.toFinset).get js := by
      simpa only [Fin.getElem_fin,List.get_eq_getElem,List.getElem_map,is,js] using hp
    have h := List.nodup_iff_injective_get.mp hnd hh
    exact Fin.ext (by simpa only [is,js] using congrArg Fin.val h)
  have hcard : rows.length = Fintype.card G.Face := by
    have h := G.actual_face_card
    omega
  let e : Fin rows.length ≃ G.Face :=
    (finCongr hcard).trans (Fintype.equivFin G.Face).symm
  have hs : Function.Surjective (e.symm ∘ T.face) :=
    Finite.surjective_of_injective (e.symm.injective.comp hinj)
  refine ⟨hinj,?_⟩
  intro f
  obtain ⟨i,hi⟩ := hs (e.symm f)
  exact ⟨i,e.symm.injective hi⟩

def faceEquiv (hshape : tableShapeCheck G.boundary.count rows = true) :
    Fin rows.length ≃ G.Face := Equiv.ofBijective T.face (T.complete_of_shape hshape)

end ActualTable

/-- Unconditional actual B12 extraction, strengthened to all 17 sites and
all 20 original faces. The pivot is the same one used for every rod. -/
theorem actual_b12_complete_table (S : SupportedCycle G)
    (hB : G.boundary.count=12) :
    ∃ p : Parameter,p∈DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain ∧
      ∃ T : G.ActualTable ((fullFaces p).map faceVertices),Function.Bijective T.face := by
  obtain ⟨p,hp,⟨T⟩⟩ := G.actual_b12_table S hB
  refine ⟨p,hp,T,T.complete_of_shape ?_⟩
  rw [hB]
  exact List.all_eq_true.mp b12_tables_complete_shape p hp

/-- The reduced bare domain is obtained continuously from the same cover;
the finite gate then certifies every face, not only the role subnetwork. -/
theorem actual_bare_complete_table (S : SupportedCycle G)
    (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary) :
    ∃ p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter,p.b=G.boundary.count ∧ p∈DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain ∧
      ∃ T : G.ActualTable (DiskCovering.N17.Lower.Classification.BareRoles.faces p),Function.Bijective T.face := by
  obtain ⟨p,hcount,hp,⟨T⟩⟩ := G.actual_bare_reduced_table S hB hBB
  refine ⟨p,hcount,hp,T,T.complete_of_shape ?_⟩
  rw [← hcount]
  exact List.all_eq_true.mp bare_tables_complete_shape p hp

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
