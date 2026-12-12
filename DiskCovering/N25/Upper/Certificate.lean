module

public import DiskCovering.N25.Upper.Frame

@[expose] public section

/-! Exact finite geometry gates and their interpretation for the actual
normalized configuration.  Neither real coordinates nor continuous coverage
assertions are fields of the certificate. -/

namespace DiskCovering.N25.Upper.UpperCertificate
open Root (radius_pos radius_sq sqrt_two_sq)
open Geometry.Basic (cross sqNorm vsmul)
open DiskCovering.N25.Upper.QuadraticMeshCertificate

/-- All finite metric and orientation obligations in the original data. -/
def GeometryCheck : Prop :=
  (∀ i : Fin 16, normQ (DiskCovering.N25.Upper.UpperData.anchorData i) = (9, 6)) ∧
  (∀ i : Fin 16,
    distQ (DiskCovering.N25.Upper.UpperData.anchorData i)
      (DiskCovering.N25.Upper.UpperData.centerData (DiskCovering.N25.Upper.UpperData.boundaryCenter i)) = (1, 0) ∧
    distQ (DiskCovering.N25.Upper.UpperData.anchorData i)
      (DiskCovering.N25.Upper.UpperData.centerData (DiskCovering.N25.Upper.UpperData.boundaryCenter (DiskCovering.N25.Upper.UpperData.next i))) = (1, 0)) ∧
  (∀ k : Fin 32, ∀ j : Fin 3,
    distQ (DiskCovering.N25.Upper.UpperData.witnessData k)
      (DiskCovering.N25.Upper.UpperData.centerData (DiskCovering.N25.Upper.UpperData.centerIndices k j)) = (1, 0)) ∧
  (∀ i : Fin 16, Positive (crossQ (DiskCovering.N25.Upper.UpperData.anchorData i)
    (DiskCovering.N25.Upper.UpperData.anchorData (DiskCovering.N25.Upper.UpperData.next i)))) ∧
  DiskCovering.N25.Upper.UpperData.anchorData 8 = -DiskCovering.N25.Upper.UpperData.anchorData 0

instance : Decidable GeometryCheck := by
  unfold GeometryCheck
  infer_instance

def checkGeometry : Bool := decide GeometryCheck

def checkMesh : Bool := DiskCovering.N25.Upper.QuadraticMeshCertificate.check DiskCovering.N25.Upper.UpperData.vertexData DiskCovering.N25.Upper.UpperData.steps

/-- These gates are evaluated by Lean on the actual pure coordinate table. -/
theorem geometry_actual_check : checkGeometry = true := by decide +kernel

theorem mesh_actual_check : checkMesh = true := by decide +kernel

theorem geometry_facts : GeometryCheck := of_decide_eq_true geometry_actual_check

theorem anchors_unit (i : Fin 16) : sqNorm (anchors i) = 1 := by
  have hraw : sqNorm (denote (DiskCovering.N25.Upper.UpperData.anchorData i)) = 9 + 6 * Real.sqrt 2 := by
    rw [← normQ_sound, geometry_facts.1 i]
    norm_num [DiskCovering.N25.Upper.QuadraticPair.real, DiskCovering.N25.Upper.QuadraticPair.value]
  rw [anchors, scaled_norm, hraw, radius_sq]
  nlinarith [sqrt_two_sq]

theorem boundary_contacts_left (i : Fin 16) :
    sqDist (anchors i) (centers (DiskCovering.N25.Upper.UpperData.boundaryCenter i)) = radius ^ 2 := by
  rw [anchors, centers, scaled_dist, ← distQ_sound, (geometry_facts.2.1 i).1]
  simp [DiskCovering.N25.Upper.QuadraticPair.real, DiskCovering.N25.Upper.QuadraticPair.value]

theorem boundary_contacts_right (i : Fin 16) :
    sqDist (anchors i) (centers (DiskCovering.N25.Upper.UpperData.boundaryCenter (DiskCovering.N25.Upper.UpperData.next i))) = radius ^ 2 := by
  rw [anchors, centers, scaled_dist, ← distQ_sound, (geometry_facts.2.1 i).2]
  simp [DiskCovering.N25.Upper.QuadraticPair.real, DiskCovering.N25.Upper.QuadraticPair.value]

theorem center_contacts (k : Fin 32) (j : Fin 3) :
    sqDist (witnesses k) (centers (DiskCovering.N25.Upper.UpperData.centerIndices k j)) = radius ^ 2 := by
  rw [witnesses, centers, scaled_dist, ← distQ_sound, geometry_facts.2.2.1 k j]
  simp [DiskCovering.N25.Upper.QuadraticPair.real, DiskCovering.N25.Upper.QuadraticPair.value]

theorem fan_positive (i : Fin 16) :
    0 < cross (anchors i) (anchors (DiskCovering.N25.Upper.UpperData.next i)) := by
  rw [anchors, anchors, scaled_cross]
  have hp : 0 < cross (denote (DiskCovering.N25.Upper.UpperData.anchorData i))
      (denote (DiskCovering.N25.Upper.UpperData.anchorData (DiskCovering.N25.Upper.UpperData.next i))) := by
    simpa only [crossQ_sound] using positive_sound (geometry_facts.2.2.2.1 i)
  exact mul_pos (sq_pos_of_pos radius_pos) hp

theorem anchor_antipodal : anchors 8 = vsmul (-1) (anchors 0) := by
  unfold anchors
  rw [geometry_facts.2.2.2.2, denote_neg]
  apply Prod.ext <;> dsimp [vsmul] <;> ring

theorem mesh_valid : ∀ s ∈ DiskCovering.N25.Upper.UpperData.steps, s.Valid vertices := by
  exact check_scaled_sound DiskCovering.N25.Upper.UpperData.vertexData DiskCovering.N25.Upper.UpperData.steps radius_pos mesh_actual_check

end DiskCovering.N25.Upper.UpperCertificate
