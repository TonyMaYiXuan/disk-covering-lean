module

public import DiskCovering.N25.Configuration

@[expose] public section

/-! Exact finite geometry gates and their interpretation for the actual
normalized configuration.  Neither real coordinates nor continuous coverage
assertions are fields of the certificate. -/

namespace DiskCovering.N25.UpperCertificate
open QuadraticMeshCertificate

/-- All finite metric and orientation obligations in the original data. -/
def GeometryCheck : Prop :=
  (∀ i : Fin 16, normQ (UpperData.anchorData i) = (9, 6)) ∧
  (∀ i : Fin 16,
    distQ (UpperData.anchorData i)
      (UpperData.centerData (UpperData.boundaryCenter i)) = (1, 0) ∧
    distQ (UpperData.anchorData i)
      (UpperData.centerData (UpperData.boundaryCenter (UpperData.next i))) = (1, 0)) ∧
  (∀ k : Fin 32, ∀ j : Fin 3,
    distQ (UpperData.witnessData k)
      (UpperData.centerData (UpperData.centerIndices k j)) = (1, 0)) ∧
  (∀ i : Fin 16, Positive (crossQ (UpperData.anchorData i)
    (UpperData.anchorData (UpperData.next i)))) ∧
  UpperData.anchorData 8 = -UpperData.anchorData 0

instance : Decidable GeometryCheck := by
  unfold GeometryCheck
  infer_instance

def checkGeometry : Bool := decide GeometryCheck

def checkMesh : Bool := QuadraticMeshCertificate.check UpperData.vertexData UpperData.steps

/-- These gates are evaluated by Lean on the actual pure coordinate table. -/
theorem geometry_actual_check : checkGeometry = true := by decide +kernel

theorem mesh_actual_check : checkMesh = true := by decide +kernel

theorem geometry_facts : GeometryCheck := of_decide_eq_true geometry_actual_check

theorem anchors_unit (i : Fin 16) : sqNorm (anchors i) = 1 := by
  have hraw : sqNorm (denote (UpperData.anchorData i)) = 9 + 6 * Real.sqrt 2 := by
    rw [← normQ_sound, geometry_facts.1 i]
    norm_num [QuadraticPair.real, QuadraticPair.value]
  rw [anchors, scaled_norm, hraw, radius_sq]
  nlinarith [sqrt_two_sq]

theorem boundary_contacts_left (i : Fin 16) :
    sqDist (anchors i) (centers (UpperData.boundaryCenter i)) = radius ^ 2 := by
  rw [anchors, centers, scaled_dist, ← distQ_sound, (geometry_facts.2.1 i).1]
  simp [QuadraticPair.real, QuadraticPair.value]

theorem boundary_contacts_right (i : Fin 16) :
    sqDist (anchors i) (centers (UpperData.boundaryCenter (UpperData.next i))) = radius ^ 2 := by
  rw [anchors, centers, scaled_dist, ← distQ_sound, (geometry_facts.2.1 i).2]
  simp [QuadraticPair.real, QuadraticPair.value]

theorem center_contacts (k : Fin 32) (j : Fin 3) :
    sqDist (witnesses k) (centers (UpperData.centerIndices k j)) = radius ^ 2 := by
  rw [witnesses, centers, scaled_dist, ← distQ_sound, geometry_facts.2.2.1 k j]
  simp [QuadraticPair.real, QuadraticPair.value]

theorem fan_positive (i : Fin 16) :
    0 < cross (anchors i) (anchors (UpperData.next i)) := by
  rw [anchors, anchors, scaled_cross]
  have hp : 0 < cross (denote (UpperData.anchorData i))
      (denote (UpperData.anchorData (UpperData.next i))) := by
    simpa only [crossQ_sound] using positive_sound (geometry_facts.2.2.2.1 i)
  exact mul_pos (sq_pos_of_pos radius_pos) hp

theorem anchor_antipodal : anchors 8 = vsmul (-1) (anchors 0) := by
  unfold anchors
  rw [geometry_facts.2.2.2.2, denote_neg]
  apply Prod.ext <;> dsimp [vsmul] <;> ring

theorem mesh_valid : ∀ s ∈ UpperData.steps, s.Valid vertices := by
  exact check_scaled_sound UpperData.vertexData UpperData.steps radius_pos mesh_actual_check

end DiskCovering.N25.UpperCertificate
