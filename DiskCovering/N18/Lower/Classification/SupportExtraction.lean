module

public import DiskCovering.N18.Lower.Classification.SupportExtractionRay
public import DiskCovering.N18.Lower.Classification.GuardCapacityCircle

@[expose] public section

/-! The requested circle interface, now produced from the actual strict
competitor.  The same circle, actual supporting BII faces, guards, filling,
and origin face are kept together. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (thresholdU thresholdU_pos)
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def SupportedExtraction.support (S : SupportedExtraction P) (i : Fin S.circle.length) :
    EdgeSupport P (S.circle.vertex i) (S.circle.vertex (finRotate S.circle.length i)) :=
  Classical.choice (innerBoundary_supported P _ (S.circle.edge_mem i))

theorem SupportedExtraction.length_ge_three (S : SupportedExtraction P) : 3 ≤ S.circle.length :=
  S.circle.length_ge_three
    (fun v hv => innerBoundary_ne P (v,v) hv rfl)
    (fun u v huv hvu => innerBoundary_no_reverse P (u,v) huv hvu)

def SupportedExtraction.toSupportedCircle (S : SupportedExtraction P) :
    SupportedCircle P S.circle.length where
  vertex := S.circle.vertex
  injective := S.circle.vertex_injective
  next := finRotate S.circle.length
  next_ne := by
    intro i hi
    exact innerBoundary_ne P _ (S.circle.edge_mem i) (by rw [hi])
  connected := by
    intro i j
    refine ⟨S.circle.length-i.val+j.val, ?_⟩
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    have hi : i.val ≤ S.circle.length := i.isLt.le
    have heq : i.val + (S.circle.length-i.val+j.val) = S.circle.length+j.val := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  guard := fun i => (S.support P i).guard
  face := fun i => (S.support P i).face
  first_mem := fun i => (S.support P i).first_mem
  second_mem := fun i => (S.support P i).second_mem
  owner_mem := fun i => (S.support P i).owner_mem
  inner := fun i => (innerBoundary_endpoints P _ (S.circle.edge_mem i)).1
  covers_directions := by
    exact DiskCovering.N18.Lower.Classification.GuardCapacityCircle.ray_cover_shadow_sum_of_witness
      (fun i => P.diagram.center (S.circle.vertex i))
      (fun i => P.diagram.center (S.circle.vertex (finRotate S.circle.length i)))
      (fun i => P.facePoint (S.support P i).face)
      (fun _ => (thresholdU : ℝ))
      (fun _ => thresholdU_pos.le)
      (fun i => P.face_length_gt_U (S.support P i).guard (S.support P i).face
        (S.support P i).owner_mem)
      (fun i => P.face_rods_U (S.support P i).face (S.support P i).first_mem)
      (fun i => P.face_rods_U (S.support P i).face (S.support P i).second_mem)
      (S.ray_cover P)

theorem SupportedExtraction.toSupportedCircle_rayCover (S : SupportedExtraction P) :
    (S.toSupportedCircle P).RayCover := S.ray_cover P

/-- The actual extraction, including all geometry needed by the F/G/J
ledger.  The cardinality k and guard word are outputs, never hypotheses. -/
theorem actual_supported_circle : ∃ k : ℕ, ∃ C : SupportedCircle P k,
    3 ≤ k ∧ C.RayCover ∧ Nonempty P.OriginFace := by
  obtain ⟨S⟩ := supportedExtraction_exists P
  exact ⟨S.circle.length, S.toSupportedCircle P, S.length_ge_three P,
    S.toSupportedCircle_rayCover P, ⟨S.origin⟩⟩

/-- The five retained cardinality branches now follow from the actual
diagram, its actual supported circle and its actual origin-containing face. -/
theorem SupportedExtraction.actual_eighteen (S : SupportedExtraction P) :
    P.diagram.m = 18 ∧
    ((P.boundary.count = 11 ∧ P.innerSites.card = 7 ∧ S.circle.length = 7) ∨
     (P.boundary.count = 11 ∧ P.innerSites.card = 7 ∧ S.circle.length = 6) ∨
     (P.boundary.count = 12 ∧ P.innerSites.card = 6 ∧ S.circle.length = 6) ∨
     (P.boundary.count = 12 ∧ P.innerSites.card = 6 ∧ S.circle.length = 5) ∨
     (P.boundary.count = 13 ∧ P.innerSites.card = 5 ∧ S.circle.length = 5)) :=
  (S.toSupportedCircle P).actual_eighteen (S.toSupportedCircle_rayCover P) S.origin

end
end DiskCovering.N18.Lower.Classification.ActualDisk
