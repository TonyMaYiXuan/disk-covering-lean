module

public import DiskCovering.N12.Lower.Classification.ActualData
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors

@[expose] public section

/-!
# Boundary-first labels of the same actual cover

The map below is a bijection: no padding or duplicate center is introduced.
It puts the actual cyclic boundary owners in slots `0,...,B-1` and uses
the other `I` slots for precisely the actual interior sites.  All faces,
their one shared witness, and their rods are transported by this map.
-/

namespace DiskCovering.N12.Lower.Classification.ActualCoverData
open Geometry.Basic (Rotation)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors

noncomputable section

variable {target arcCap : ℝ} (D : ActualCoverData target arcCap)

theorem exists_boundaryFirstEquiv :
    ∃ e : Equiv.Perm (Fin D.N), ∀ i : Fin D.B,
      e ⟨i.val, by exact i.isLt.trans (show D.B < D.N from D.boundary_lt_sites)⟩ = D.owner i := by
  obtain ⟨f, hsurj, hboundary⟩ := exists_surjective_site_map
    D.boundary_lt_sites.le (le_refl D.N) D.owner D.owner_injective
    (fun j : Fin (D.N-D.N) => by have h := j.isLt; omega)
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hboundary⟩

def boundaryFirstEquiv : Equiv.Perm (Fin D.N) :=
  Classical.choose D.exists_boundaryFirstEquiv

theorem boundaryFirstEquiv_boundary (i : Fin D.B) :
    D.boundaryFirstEquiv ⟨i.val, by exact i.isLt.trans (show D.B < D.N from D.boundary_lt_sites)⟩ =
      D.owner i :=
  Classical.choose_spec D.exists_boundaryFirstEquiv i

/-- Exact `B+I` labels; equality with the actual site count is proved. -/
def labels : Fin (D.B+D.I) ≃ Fin D.N :=
  (finCongr D.boundary_add_interior).trans D.boundaryFirstEquiv

def boundaryLabel (i : Fin D.B) : Fin (D.B+D.I) :=
  ⟨i.val, by have h := i.isLt; omega⟩

theorem labels_boundary (i : Fin D.B) :
    D.labels (D.boundaryLabel i) = D.owner i := by
  change D.boundaryFirstEquiv _ = D.owner i
  rw [← D.boundaryFirstEquiv_boundary i]
  apply congrArg D.boundaryFirstEquiv
  apply Fin.ext
  rfl

def labeledCenter (i : Fin (D.B+D.I)) : Point := D.center (D.labels i)

theorem labeledCenter_boundary (i : Fin D.B) :
    D.labeledCenter (D.boundaryLabel i) = D.center (D.owner i) := by
  simp only [labeledCenter, D.labels_boundary]

theorem labeledCenter_injective : Function.Injective D.labeledCenter :=
  D.center_injective.comp D.labels.injective

theorem labeled_cover : covers (D.B+D.I) D.labeledCenter D.ρ := by
  refine ⟨D.radius_nonneg, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := D.cover.2 p hp
  refine ⟨D.labels.symm i, ?_⟩
  simpa only [labeledCenter, Equiv.apply_symm_apply] using hi

theorem labeled_boundary_rods (i : Fin D.B) :
    sqDist (D.anchorLift i.castSucc) (D.labeledCenter (D.boundaryLabel i)) ≤ D.ρ^2 ∧
    sqDist (D.anchorLift i.succ) (D.labeledCenter (D.boundaryLabel i)) ≤ D.ρ^2 := by
  simpa only [D.labeledCenter_boundary] using D.boundary_rods i

/-- Right-end anchors match the contract's edge `(i,i+1)` convention.
The companion `anchorLift` retains the initial zero angle. -/
def switchAnchor (i : Fin D.B) : Point := D.anchorLift i.succ

theorem switchAnchor_eq (i : Fin D.B) :
    D.switchAnchor i = D.alignment.apply (D.cycle.switch i) := by
  exact D.anchorLift_eq i.succ

theorem switchAnchor_rods (i : Fin D.B) :
    sqDist (D.switchAnchor i) (D.labeledCenter (D.boundaryLabel i)) ≤ D.ρ^2 ∧
    sqDist (D.switchAnchor i)
      (D.labeledCenter (D.boundaryLabel (D.cycle.next i))) ≤ D.ρ^2 := by
  have hp := D.cycle.switch_cells i
  rw [D.switchAnchor_eq, D.labeledCenter_boundary, D.labeledCenter_boundary]
  change sqDist (D.alignment.apply _) (D.alignment.apply _) ≤ D.ρ^2 ∧
    sqDist (D.alignment.apply _) (D.alignment.apply _) ≤ D.ρ^2
  simp only [Geometry.Basic.Rotation.sqDist_apply]
  exact ⟨cell_distance_le D.prepared.cover hp.1,
    cell_distance_le D.prepared.cover hp.2⟩

def labeledFace (f : D.Face) : Finset (Fin (D.B+D.I)) :=
  f.val.map D.labels.symm.toEmbedding

theorem labeledFace_card (f : D.Face) : (D.labeledFace f).card = 3 := by
  simp only [labeledFace, Finset.card_map, f.card]

theorem mem_labeledFace (f : D.Face) (i : Fin (D.B+D.I)) :
    i ∈ D.labeledFace f ↔ D.labels i ∈ f.val := by
  simp only [labeledFace, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, heq⟩
    rw [← heq]
    simpa only [Equiv.apply_symm_apply] using hj
  · intro hi
    exact ⟨D.labels i, hi, D.labels.symm_apply_apply i⟩

theorem labeledFace_injective : Function.Injective D.labeledFace := by
  intro f g hfg
  apply Subtype.ext
  ext j
  have h : D.labels.symm j ∈ D.labeledFace f ↔
      D.labels.symm j ∈ D.labeledFace g := by rw [hfg]
  simpa only [D.mem_labeledFace, Equiv.apply_symm_apply] using h

theorem labeled_face_rods (f : D.Face) {i : Fin (D.B+D.I)}
    (hi : i ∈ D.labeledFace f) :
    sqDist (D.faceWitness f) (D.labeledCenter i) ≤ D.ρ^2 :=
  D.faceWitness_rods f ((D.mem_labeledFace f i).1 hi)

/-- The complete actual finite face table in the boundary-first labels. -/
def faceTable : Finset (Finset (Fin (D.B+D.I))) :=
  Finset.univ.image D.labeledFace

theorem faceTable_card : D.faceTable.card = D.faces.card := by
  simp only [faceTable, Finset.card_image_of_injective _ D.labeledFace_injective,
    Finset.card_univ, Fintype.card_coe]
  rfl

theorem faceTable_members_card (s : Finset (Fin (D.B+D.I)))
    (hs : s ∈ D.faceTable) : s.card = 3 := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hs
  exact D.labeledFace_card f

theorem faceTable_witnesses (s : Finset (Fin (D.B+D.I)))
    (hs : s ∈ D.faceTable) :
    ∃ p : Point, inUnitDisk p ∧
      ∀ i ∈ s, sqDist p (D.labeledCenter i) ≤ D.ρ^2 := by
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨D.faceWitness f, D.faceWitness_in_disk f,
    fun _ hi => D.labeled_face_rods f hi⟩


end
end DiskCovering.N12.Lower.Classification.ActualCoverData
