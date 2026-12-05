module

public import DiskCovering.N22.Lower.Residual.RadialBudgets
public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Residual.NetAngleTransport
public import DiskCovering.N22.Lower.Classification.ActualRadialResources
public import DiskCovering.N22.Lower.Classification.DirectionalResources

@[expose] public section

/-! Actual endpoint occurrences and their common-owner radial geometry.
Occurrences preserve identity: a vertex on two edges occurs twice and pays
two halves of the same radial footprint.  No independent endpoint radii or
owner arcs are introduced. -/

namespace DiskCovering.N22.Classification

open scoped BigOperators
open Residual RectangleGate RadialBudgets
noncomputable section

def normalizeU (p : Point) : Point := vsmul (1/U) p

theorem normalizeU_length (p : Point) : length (normalizeU p)=length p/U := by
  rw [normalizeU,RelativeLiftAngle.length_smul (by norm_num [U] : (0 : ℝ) ≤ 1/U)]
  ring

theorem normalizeU_sqDist (p q : Point) :
    sqDist (normalizeU p) (normalizeU q)=sqDist p q/U^2 := by
  dsimp [normalizeU,vsmul,sqDist]
  field_simp [show U≠0 by norm_num [U]]

theorem normalizeU_sqNorm (p : Point) : sqNorm (normalizeU p)=sqNorm p/U^2 := by
  dsimp [normalizeU,vsmul,sqNorm]
  field_simp [show U≠0 by norm_num [U]]

theorem normalizeU_angle {p q : Point} (hp : 0<length p) (hq : 0<length q) :
    VectorAngle.angle (normalizeU p) (normalizeU q)=VectorAngle.angle p q :=
  RelativeLiftAngle.angle_smul (by norm_num [U]) (by norm_num [U]) hp hq

theorem normalizeU_contact {p q : Point} (h : sqDist p q≤U^2) :
    sqDist (normalizeU p) (normalizeU q)≤1 := by
  rw [normalizeU_sqDist]
  exact (div_le_one (by norm_num [U] : (0 : ℝ)<U^2)).2 h

private theorem sqDist_comm' (p q : Point) : sqDist p q=sqDist q p := by
  dsimp [sqDist]
  ring

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

abbrev Endpoint := Fin C.cycle.length × Fin 2

def endpointVertex (e : C.Endpoint) : Fin C.cycle.length :=
  if e.2=0 then e.1 else finRotate C.cycle.length e.1

theorem endpointVertex_zero (i : Fin C.cycle.length) :
    C.endpointVertex (i,0) = i := by
  unfold endpointVertex
  rw [ite_eq_left (rfl : (0 : Fin 2) = 0)]

theorem endpointVertex_one (i : Fin C.cycle.length) :
    C.endpointVertex (i,1) = finRotate C.cycle.length i := by
  unfold endpointVertex
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

def endpointPoint (e : C.Endpoint) : Point := D.center (C.cycle.vertex (C.endpointVertex e))

def endpointAngle (e : C.Endpoint) : ℝ :=
  VectorAngle.angle (C.outsideWitness e.1) (C.endpointPoint e)/Real.pi

def endpoints (j : Fin C.K) : Finset C.Endpoint := C.supportFiber j ×ˢ Finset.univ

def ordinaryEndpoints (o : Fin C.cycle.length) (j : Fin C.K) : Finset C.Endpoint :=
  (C.endpoints j).filter (fun e => C.endpointVertex e≠o)

theorem endpoint_rods (e : C.Endpoint) :
    sqDist (C.endpointPoint e) (C.outsideWitness e.1)≤U^2 := by
  rcases e with ⟨i,b⟩
  fin_cases b
  · simpa [endpointPoint,endpointVertex,edgeStart] using (C.outside_witness_rods i).1
  · simpa [endpointPoint,endpointVertex,edgeEnd] using (C.outside_witness_rods i).2.1

theorem endpoint_owner {j : Fin C.K} {e : C.Endpoint} (he : e∈C.endpoints j) :
    (C.support e.1).owner=C.usedOwner j :=
  (C.mem_supportFiber e.1 j).1 (Finset.mem_product.mp he).1

theorem endpoint_positive (e : C.Endpoint) : 0<length (C.endpointPoint e) :=
  C.vertex_length_pos (C.endpointVertex e)

theorem normalized_endpoint_positive (e : C.Endpoint) :
    0<length (normalizeU (C.endpointPoint e)) := by
  rw [normalizeU_length]
  exact div_pos (C.endpoint_positive e) (by norm_num [U])

theorem normalized_endpoint_radius (e : C.Endpoint) :
    length (normalizeU (C.endpointPoint e))=C.normalizedRadius (C.endpointVertex e) := by
  rw [normalizeU_length]
  rfl

theorem endpoint_witness_lower {j : Fin C.K} {e : C.Endpoint} (he : e∈C.endpoints j) :
    RadialCalculus.radial U (C.arcPartition.usedArc j)-1 ≤
      length (normalizeU (C.outsideWitness e.1)) := by
  have hh := C.outside_witness_length_lower e.1
  rw [C.endpoint_owner he] at hh
  rw [normalizeU_length]
  apply (le_div_iff₀ (by norm_num [U] : (0 : ℝ)<U)).2
  change (ownerDistance (D.arc (C.usedOwner j))-1)*U ≤ _
  rwa [mul_comm]

def ordinaryEndpointGeometry (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j) :
    Geometry .ordinary (C.arcPartition.usedArc j) (C.normalizedRadius (C.endpointVertex e)) :=
  Geometry.ofOrdinary (normalizeU (C.outsideWitness e.1)) (normalizeU (C.endpointPoint e))
    (C.normalized_endpoint_positive e) (C.normalized_endpoint_radius e)
    (C.endpoint_witness_lower he)
    (normalizeU_contact (by rw [sqDist_comm']; exact C.endpoint_rods e))

def markedEndpointGeometry (k : Kind) (hk : k=.markedSingle ∨ k=.markedMixed)
    (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    Geometry k (C.arcPartition.usedArc j) (C.normalizedRadius (C.endpointVertex e)) :=
  Geometry.ofMarked hk (normalizeU (C.outsideWitness e.1)) (normalizeU (C.endpointPoint e))
    (C.normalized_endpoint_positive e) (C.normalized_endpoint_radius e)
    (C.endpoint_witness_lower he)
    (normalizeU_contact (by rw [sqDist_comm']; exact C.endpoint_rods e)) hT

theorem ordinaryEndpointGeometry_angle (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j) :
    (C.ordinaryEndpointGeometry j e he).angle=C.endpointAngle e := by
  dsimp [ordinaryEndpointGeometry,Geometry.ofOrdinary,Geometry.angle,endpointAngle]
  rw [normalizeU_angle
    (lt_trans (by norm_num [U] : (0 : ℝ)<U) (C.outside_witness_avoids_origin e.1))
    (C.endpoint_positive e)]

theorem markedEndpointGeometry_angle (k : Kind) (hk : k=.markedSingle ∨ k=.markedMixed)
    (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    (C.markedEndpointGeometry k hk j e he hT).angle=C.endpointAngle e := by
  dsimp [markedEndpointGeometry,Geometry.ofMarked,Geometry.angle,endpointAngle]
  rw [normalizeU_angle
    (lt_trans (by norm_num [U] : (0 : ℝ)<U) (C.outside_witness_avoids_origin e.1))
    (C.endpoint_positive e)]

def ownerEndpointAngle (j : Fin C.K) (e : C.Endpoint) : ℝ :=
  VectorAngle.angle (D.center (D.boundary.owner (C.usedOwner j)))
    (C.endpointPoint e)/Real.pi

def lensEndpointGeometry (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j)
    (hmarked : D.originSite∈(C.support e.1).outside.val) :
    Geometry .lens (C.arcPartition.usedArc j) (C.normalizedRadius (C.endpointVertex e)) := by
  let O := D.center (D.boundary.owner (C.usedOwner j))
  let w := C.outsideWitness e.1
  have ho : D.boundary.owner (C.usedOwner j)∈(C.support e.1).outside.val := by
    rw [(C.support e.1).outside_eq,C.endpoint_owner he]
    simp
  have hO3 := D.origin_face_owner_length (C.support e.1).outside (C.usedOwner j) hmarked ho
  have hw2 := D.origin_face_witness_length (C.support e.1).outside hmarked
  have hO : RadialCalculus.radial U (C.arcPartition.usedArc j)≤length (normalizeU O) := by
    rw [normalizeU_length]
    exact D.ownerDistance_le_length (C.usedOwner j)
  have hO3' : length (normalizeU O)≤3 := by
    rw [normalizeU_length]
    exact (div_le_iff₀ (by norm_num [U] : (0 : ℝ)<U)).2 hO3
  have hw : sqNorm (normalizeU w)≤4 := by
    rw [normalizeU_sqNorm]
    apply (div_le_iff₀ (by norm_num [U] : (0 : ℝ)<U^2)).2
    rw [← length_sq]
    dsimp [w,outsideWitness] at *
    nlinarith [length_nonneg (D.witness (C.support e.1).outside)]
  exact Geometry.ofLens (normalizeU O) (normalizeU w) (normalizeU (C.endpointPoint e))
    (C.normalized_endpoint_positive e) (C.normalized_endpoint_radius e) hO hO3' hw
    (normalizeU_contact (D.witness_rod_U (C.support e.1).outside ho))
    (normalizeU_contact (C.endpoint_rods e))

theorem lensEndpointGeometry_angle (j : Fin C.K) (e : C.Endpoint)
    (he : e∈C.endpoints j) (hmarked : D.originSite∈(C.support e.1).outside.val) :
    (C.lensEndpointGeometry j e he hmarked).angle=C.ownerEndpointAngle j e := by
  dsimp [lensEndpointGeometry,Geometry.ofLens,Geometry.angle,ownerEndpointAngle]
  rw [normalizeU_angle
    (lt_trans (by norm_num [U] : (0 : ℝ)<2*U) (D.owner_length_gt_two_U _))
    (C.endpoint_positive e)]

/-- The origin estimate uses the actual common outside witness of this
endpoint, with its original physical owner arc. -/
theorem endpoint_origin_angle (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K)
    (e : C.Endpoint) (he : e∈C.endpoints j) (heo : C.endpointVertex e=o) :
    C.endpointAngle e≤RectangleGate.H (C.arcPartition.usedArc j) := by
  have hp : length (C.endpointPoint e)≤U := by
    dsimp [endpointPoint]
    rw [heo,ho]
    exact D.originSite_length.trans D.rho_lt_U.le
  have h := C.outside_endpoint_origin_angle e.1 (C.endpoint_rods e) hp
  rw [← RelativeLiftAngle.angle_eq_abs_lift_of_disk
    (by norm_num [U] : (0 : ℝ)≤U) (C.outside_witness_avoids_origin e.1) (C.endpoint_rods e)] at h
  have hd := div_le_div_of_nonneg_right h Real.pi_pos.le
  rw [C.endpoint_owner he] at hd
  exact hd

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Classification
