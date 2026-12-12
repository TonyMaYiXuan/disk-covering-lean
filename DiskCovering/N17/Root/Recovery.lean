module

public import DiskCovering.N17.Root.RecoveryDefinition
public import DiskCovering.N17.Root.Binding
public import DiskCovering.N17.Root.Bounds

@[expose] public section

/-! Exact recovery of the original 157-coordinate gauge.  The same 81-root
provides the centers, rods, anchors, squared radius and multipliers. -/

namespace DiskCovering.N17.Root
open Geometry.Basic (sqNorm)

open SparseQuadratic

/-- Rotation by the conjugate of the first unit anchor. -/
noncomputable def recoveryRotation (z : Fin 81 → ℝ) (p : Point) : Point :=
  (z 0 * p.1 + z 1 * p.2, z 0 * p.2 - z 1 * p.1)

theorem root_first_anchor_unit {z : Fin 81 → ℝ} (hz : RootSpec z) :
    (z 0)^2 + (z 1)^2 = 1 := by
  have h := hz.2 32
  norm_num [equation] at h
  nlinarith

theorem recoveryRotation_sqDist (z : Fin 81 → ℝ) (p q : Point) :
    sqDist (recoveryRotation z p) (recoveryRotation z q) =
      ((z 0)^2 + (z 1)^2) * sqDist p q := by
  simp only [recoveryRotation, sqDist]
  ring

theorem recoveryRotation_sqNorm (z : Fin 81 → ℝ) (p : Point) :
    sqNorm (recoveryRotation z p) = ((z 0)^2 + (z 1)^2) * sqNorm p := by
  simp only [recoveryRotation, sqNorm]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
theorem recovered_node {z : Fin 81 → ℝ} (hz : RootSpec z) (i : Fin 42) :
    OriginalData.node (recovered z) i = recoveryRotation z (RecoveryData.rawNode z i) := by
  have hunit := root_first_anchor_unit hz
  fin_cases i <;> apply Prod.ext <;>
    norm_num [OriginalData.node, recovered, RecoveryData.rows, eval,
      linearEval, quadraticEval, RecoveryData.rawNode, recoveryRotation]
  all_goals ring_nf
  nlinarith [hunit]

set_option maxHeartbeats 0 in
theorem raw_rod_binding (z : Fin 81 → ℝ) (e : Fin 63) :
    sqDist (RecoveryData.rawNode z (OriginalData.edges e).1)
      (RecoveryData.rawNode z (OriginalData.edges e).2) - z 42 =
      equation z (RecoveryData.rodEquation e) := by
  fin_cases e <;>
    norm_num [OriginalData.edges, RecoveryData.rawNode, RecoveryData.rodEquation,
      sqDist, equation] <;> ring

set_option maxHeartbeats 0 in
theorem raw_unit_binding (z : Fin 81 → ℝ) (i : Fin 12) :
    sqNorm (RecoveryData.rawNode z ⟨i.val, by omega⟩) - 1 =
      equation z (RecoveryData.unitEquation i) := by
  fin_cases i <;>
    norm_num [RecoveryData.rawNode, RecoveryData.unitEquation, sqNorm, equation] <;> ring

theorem recovered_squaredRadius (z : Fin 81 → ℝ) : recovered z 82 = z 42 := by
  norm_num [recovered, RecoveryData.rows, eval, linearEval, quadraticEval]

theorem recovered_rods {z : Fin 81 → ℝ} (hz : RootSpec z) (e : Fin 63) :
    sqDist (OriginalData.node (recovered z) (OriginalData.edges e).1)
      (OriginalData.node (recovered z) (OriginalData.edges e).2) = recovered z 82 := by
  rw [recovered_node hz, recovered_node hz, recoveryRotation_sqDist,
    root_first_anchor_unit hz, one_mul, recovered_squaredRadius]
  have h := raw_rod_binding z e
  rw [hz.2 (RecoveryData.rodEquation e)] at h
  linarith

theorem recovered_units {z : Fin 81 → ℝ} (hz : RootSpec z) (i : Fin 12) :
    sqNorm (OriginalData.anchors (recovered z) i) = 1 := by
  change sqNorm (OriginalData.node (recovered z) ⟨i.val, by omega⟩) = 1
  rw [recovered_node hz, recoveryRotation_sqNorm, root_first_anchor_unit hz, one_mul]
  have h := raw_unit_binding z i
  rw [hz.2 (RecoveryData.unitEquation i)] at h
  linarith

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem recovered_weight (z : Fin 81 → ℝ) (e : Fin 63) :
    recovered z ⟨83 + e.val, by omega⟩ = RecoveryData.weight z e := by
  fin_cases e <;> norm_num [recovered, RecoveryData.rows, eval,
    linearEval, quadraticEval, RecoveryData.weight] <;> ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem recovered_unitWeight (z : Fin 81 → ℝ) (a : Fin 11) :
    recovered z ⟨146 + a.val, by omega⟩ =
      RecoveryData.unitWeight z ⟨a.val + 1, by omega⟩ := by
  fin_cases a <;> norm_num [recovered, RecoveryData.rows, eval,
    linearEval, quadraticEval, RecoveryData.unitWeight] <;> ring

end DiskCovering.N17.Root
