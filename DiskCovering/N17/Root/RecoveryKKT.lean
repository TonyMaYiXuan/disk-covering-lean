module

public import DiskCovering.N17.Root.Recovery
public import DiskCovering.N17.Root.ForceIncidence
public import DiskCovering.Energy.Graph.GraphEnergy
public import DiskCovering.Energy.Graph.AnchorIsolation

@[expose] public section

/-! Stationarity in the original gauge, including all 82 free coordinate
directions.  The reduced equations are transported by the same rotation
and orbit multiplicities as the coordinates; the final work identity is
valid for every competing realization with its first anchor fixed. -/

namespace DiskCovering.N17.Root
open Energy.Graph (divergence force_work_identity scalarDivergence weightedForce)
open Geometry.Basic (dot vsmul vsub)

open scoped BigOperators

noncomputable def recoveredAnchorForce (z : Fin 81 → ℝ)
    (p : Fin 42 → Point) (v : Fin 42) : Point :=
  if h : v.val < 12 then
    vsmul (RecoveryData.unitWeight z ⟨v.val, h⟩) (p v)
  else (0, 0)

noncomputable def rotatedNodes (z : Fin 81 → ℝ) (v : Fin 42) : Point :=
  recoveryRotation z (RecoveryData.rawNode z v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- This finite identity checks the exact reflection orbit multiplicities.
Paired-node forces are one fourth of the reduced gradient; fixed-node
x-forces are one half.  No numerical approximation is used. -/
theorem rotated_force_formula (z : Fin 81 → ℝ) (v : Fin 42) :
    divergence (fun e => (OriginalData.edges e).1)
        (fun e => (OriginalData.edges e).2)
        (weightedForce OriginalData.edges (RecoveryData.weight z) (rotatedNodes z)) v +
      recoveredAnchorForce z (rotatedNodes z) v =
      recoveryRotation z (RecoveryData.reducedForce z v) := by
  fin_cases v <;> apply Prod.ext <;>
    simp only [divergence, scalarDivergence, Prod.fst_add, Prod.snd_add] <;>
    rw [← Finset.sum_filter, ForceIncidence.source_filter,
      ← Finset.sum_filter, ForceIncidence.target_filter,
      ForceIncidence.source_sum, ForceIncidence.target_sum] <;>
    simp only [ForceIncidence.sourceList, ForceIncidence.targetList] <;>
    norm_num [weightedForce, OriginalData.edges, RecoveryData.weight,
      RecoveryData.rawNode, rotatedNodes, recoveryRotation, recoveredAnchorForce,
      RecoveryData.unitWeight, RecoveryData.reducedForce, equation, vsmul, vsub] <;> ring

theorem reducedForce_zero {z : Fin 81 → ℝ} (hz : RootSpec z) (v : Fin 42) :
    RecoveryData.reducedForce z v = (0, 0) := by
  fin_cases v <;> simp [RecoveryData.reducedForce, hz.2]

theorem recovered_stationarity {z : Fin 81 → ℝ} (hz : RootSpec z) (v : Fin 42) :
    divergence (fun e => (OriginalData.edges e).1)
        (fun e => (OriginalData.edges e).2)
        (weightedForce OriginalData.edges (RecoveryData.weight z)
          (OriginalData.node (recovered z))) v +
      recoveredAnchorForce z (OriginalData.node (recovered z)) v = (0, 0) := by
  have hnodes : OriginalData.node (recovered z) = rotatedNodes z :=
    funext (recovered_node hz)
  rw [hnodes]
  rw [rotated_force_formula, reducedForce_zero hz]
  simp [recoveryRotation]

private theorem dot_add_left (a b d : Point) :
    dot (a + b) d = dot a d + dot b d := by
  dsimp [dot]
  ring

private theorem dot_vsmul_left (c : ℝ) (a b : Point) :
    dot (vsmul c a) b = c * dot a b := by
  dsimp [dot, vsmul]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The omitted original multiplier belongs to the fixed anchor zero.
Its work is zero, leaving exactly the original eleven unit constraints. -/
theorem recovered_anchor_work (z : Fin 81 → ℝ) (p q : Fin 42 → Point)
    (h0 : q 0 = p 0) :
    (∑ v : Fin 42, dot (recoveredAnchorForce z p v) (vsub (q v) (p v))) =
      ∑ a : Fin 11, RecoveryData.unitWeight z ⟨a.val + 1, by omega⟩ *
        dot (p ⟨a.val + 1, by omega⟩)
          (vsub (q ⟨a.val + 1, by omega⟩) (p ⟨a.val + 1, by omega⟩)) := by
  classical
  let term : Fin 42 → ℝ := fun v =>
    dot (recoveredAnchorForce z p v) (vsub (q v) (p v))
  change (∑ v : Fin 42, term v) = _
  rw [Fin.sum_univ_add (a := 12) (b := 30)]
  have htail : (∑ v : Fin 30, term (Fin.natAdd 12 v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp [term, recoveredAnchorForce, dot]
  rw [htail, add_zero, Fin.sum_univ_succ]
  have hfirst : term (Fin.castAdd 30 0) = 0 := by
    simp [term, recoveredAnchorForce, dot, vsmul, vsub, h0, Fin.castAdd]
  rw [hfirst, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (Fin.castAdd 30 i.succ : Fin 42) = ⟨i.val + 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.castAdd, Fin.succ]
  rw [hi]
  have h : i.val + 1 < 12 := by omega
  simp only [term, recoveredAnchorForce, dite_eq_left h]
  exact dot_vsmul_left _ _ _

theorem rod_work_identity (w : Fin 63 → ℝ) (p q : Fin 42 → Point) :
    (∑ e, w e * Energy.Graph.AnchorIsolation.rodLinear OriginalData.edges p q e) =
      2 * ∑ v, dot (divergence (fun e => (OriginalData.edges e).1)
        (fun e => (OriginalData.edges e).2)
        (weightedForce OriginalData.edges w p) v) (vsub (q v) (p v)) := by
  rw [force_work_identity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [Energy.Graph.AnchorIsolation.rodLinear, weightedForce, dot, vsmul, vsub]
  ring

/-- Actual KKT work in the precise original 157-coordinate convention.
The test realization is arbitrary; in particular it is not assumed
reflection-symmetric and need not itself satisfy any rod equality. -/
theorem recovered_work {z : Fin 81 → ℝ} (hz : RootSpec z)
    (q : Fin 42 → Point) (hq0 : q 0 = (1, 0)) :
    (∑ e : Fin 63, recovered z ⟨83 + e.val, by omega⟩ *
      Energy.Graph.AnchorIsolation.rodLinear OriginalData.edges (OriginalData.node (recovered z)) q e) +
    (∑ a : Fin 11, recovered z ⟨146 + a.val, by omega⟩ *
      (2 * dot (OriginalData.node (recovered z) ⟨a.val + 1, by omega⟩)
        (vsub (q ⟨a.val + 1, by omega⟩)
          (OriginalData.node (recovered z) ⟨a.val + 1, by omega⟩)))) = 0 := by
  simp_rw [recovered_weight, recovered_unitWeight]
  let p := OriginalData.node (recovered z)
  let d := fun v => vsub (q v) (p v)
  let D := divergence (fun e => (OriginalData.edges e).1)
    (fun e => (OriginalData.edges e).2)
    (weightedForce OriginalData.edges (RecoveryData.weight z) p)
  have hpoint (v : Fin 42) :
      dot (D v) (d v) + dot (recoveredAnchorForce z p v) (d v) = 0 := by
    have h := congrArg (fun a : Point => dot a (d v)) (recovered_stationarity hz v)
    rw [dot_add_left] at h
    simpa only [dot, zero_mul, add_zero] using h
  have hsum : (∑ v : Fin 42, dot (D v) (d v)) +
      (∑ v : Fin 42, dot (recoveredAnchorForce z p v) (d v)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun v _ => hpoint v)
  have hp0 : p 0 = (1, 0) := by simp [p, OriginalData.node]
  have hwork := recovered_anchor_work z p q (hq0.trans hp0.symm)
  change (∑ v : Fin 42, dot (recoveredAnchorForce z p v) (d v)) = _ at hwork
  rw [hwork] at hsum
  have hrod := rod_work_identity (RecoveryData.weight z) p q
  change (∑ e, RecoveryData.weight z e * Energy.Graph.AnchorIsolation.rodLinear OriginalData.edges p q e) =
    2 * ∑ v, dot (D v) (d v) at hrod
  change (∑ e, RecoveryData.weight z e * Energy.Graph.AnchorIsolation.rodLinear OriginalData.edges p q e) +
    (∑ a : Fin 11, RecoveryData.unitWeight z ⟨a.val + 1, by omega⟩ *
      (2 * dot (p ⟨a.val + 1, by omega⟩)
        (d ⟨a.val + 1, by omega⟩))) = 0
  rw [hrod]
  have ha : (∑ a : Fin 11, RecoveryData.unitWeight z ⟨a.val + 1, by omega⟩ *
      (2 * dot (p ⟨a.val + 1, by omega⟩) (d ⟨a.val + 1, by omega⟩))) =
      2 * ∑ a : Fin 11, RecoveryData.unitWeight z ⟨a.val + 1, by omega⟩ *
        dot (p ⟨a.val + 1, by omega⟩) (d ⟨a.val + 1, by omega⟩) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [ha]
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The original t-stationarity equation.  Summing the split orbit weights
recovers exactly the one original reduced normalization equation. -/
theorem recovered_weight_sum_formula (z : Fin 81 → ℝ) :
    (∑ e : Fin 63, recovered z ⟨83 + e.val, by omega⟩) = 1 - equation z 80 := by
  simp_rw [recovered_weight]
  norm_num [RecoveryData.weight, Fin.sum_univ_succ, equation]
  ring

theorem recovered_weights_sum {z : Fin 81 → ℝ} (hz : RootSpec z) :
    (∑ e : Fin 63, recovered z ⟨83 + e.val, by omega⟩) = 1 := by
  rw [recovered_weight_sum_formula, hz.2 80]
  ring

end DiskCovering.N17.Root
