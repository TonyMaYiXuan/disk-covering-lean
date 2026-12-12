module

public import DiskCovering.N11.Root.JetBinding
public import DiskCovering.N11.Root.Adapter

@[expose] public section

/-!
Actual proportional Jet motions recover the two force equations omitted
from the fixed 23-by-23 system. The remaining matrix-to-symmetry bridge
only needs to show the other free forces and anchor tangent forces vanish.
No family of roots, derivative of a radical, or implicit function theorem
is used in this finite virtual-work argument.
-/
namespace DiskCovering.N11.Root.RootVirtualWork11
open Geometry.Basic (vsmul)
open Energy.Graph (force_work_identity weightedForce)

open scoped BigOperators
open Lower.Candidate DiskCovering.N11.Root.RootBalance11 DiskCovering.N11.Root.RootJet11
noncomputable section

abbrev Edge := Lower.Candidate.Edge
abbrev Node := Lower.Candidate.Node
abbrev Anchor := Lower.Candidate.Anchor
abbrev Angle := Lower.Candidate.Angle

private theorem jet_fst_two : (2 : Lower.Exact.DualNormClosure.Jet).fst = (2 : ℝ) := rfl
private theorem velocity_scale_inl (r : ℝ) (p : JPoint) :
    velocity (Lower.Exact.QuadraticContact.scale (TrivSqZeroExt.inl r) p) =
      Geometry.Basic.vsmul r (velocity p) := by
  apply Prod.ext <;>
    simp [velocity,Lower.Exact.QuadraticContact.scale,Geometry.Basic.vsmul]

private theorem jet_snd_two : (2 : Lower.Exact.DualNormClosure.Jet).snd = 0 := rfl

private theorem actual_c0_velocity_x :
    velocity ((actual 0).nodes 9) = (-2*candidateParameters.x,0) := by
  have hmul (x : ℝ) : TrivSqZeroExt.snd
      ((2 : Lower.Exact.DualNormClosure.Jet) * Lower.Exact.DualNormClosure.seed x x) = 2*x := by
    rw [DualNumber.snd_mul]
    simp [Lower.Exact.DualNormClosure.seed,jet_fst_two,jet_snd_two]
  change (TrivSqZeroExt.snd
      (Lower.Exact.DualNormClosure.seed candidateParameters.b 0 -
        2*Lower.Exact.DualNormClosure.seed candidateParameters.x candidateParameters.x),
    TrivSqZeroExt.snd (0 : Lower.Exact.DualNormClosure.Jet)) = _
  apply Prod.ext
  · rw [TrivSqZeroExt.snd_sub]
    rw [show TrivSqZeroExt.snd (Lower.Exact.DualNormClosure.seed candidateParameters.b 0) = 0 by rfl]
    rw [hmul]
    ring
  · simp

private theorem actual_c0_velocity_b :
    velocity ((actual 1).nodes 9) = (candidateParameters.b,0) := by
  have hmul (x : ℝ) : TrivSqZeroExt.snd
      ((2 : Lower.Exact.DualNormClosure.Jet) * Lower.Exact.DualNormClosure.seed x 0) = 0 := by
    rw [DualNumber.snd_mul]
    simp [Lower.Exact.DualNormClosure.seed,jet_fst_two,jet_snd_two]
  change (TrivSqZeroExt.snd
      (Lower.Exact.DualNormClosure.seed candidateParameters.b candidateParameters.b -
        2*Lower.Exact.DualNormClosure.seed candidateParameters.x 0),
    TrivSqZeroExt.snd (0 : Lower.Exact.DualNormClosure.Jet)) = _
  apply Prod.ext
  · rw [TrivSqZeroExt.snd_sub]
    rw [show TrivSqZeroExt.snd
      (Lower.Exact.DualNormClosure.seed candidateParameters.b candidateParameters.b) = candidateParameters.b by rfl]
    rw [hmul]
    simp
  · simp

private theorem actual_c1_velocity_x :
    velocity ((actual 0).nodes 10) = (0,0) := by
  change (TrivSqZeroExt.snd (Lower.Exact.DualNormClosure.seed candidateParameters.b 0),
    TrivSqZeroExt.snd (0 : Lower.Exact.DualNormClosure.Jet)) = _
  apply Prod.ext <;> rfl

private theorem actual_c1_velocity_b :
    velocity ((actual 1).nodes 10) = (candidateParameters.b,0) := by
  change (TrivSqZeroExt.snd (Lower.Exact.DualNormClosure.seed candidateParameters.b candidateParameters.b),
    TrivSqZeroExt.snd (0 : Lower.Exact.DualNormClosure.Jet)) = _
  apply Prod.ext <;> rfl

private theorem sourceVelocity_scale (direction : Fin 2) (v : Node) :
    sourceVelocity direction v =
      Geometry.Basic.vsmul radius (velocity ((actual direction).nodes v)) := by
  change velocity
    (Lower.Exact.QuadraticContact.scale ((actual direction).R⁻¹) ((actual direction).nodes v)) = _
  rw [actual_inverse_radius direction,velocity_scale_inl]

/-- A unit normal and its quarter turn resolve every velocity. -/
theorem work_zero_of_tangent (p F velocity : Point)
    (hp : Geometry.Basic.sqNorm p = 1)
    (hr : Geometry.Basic.dot p velocity = 0)
    (ht : Geometry.Basic.dot F (quarterTurn p) = 0) :
    Geometry.Basic.dot F velocity = 0 := by
  have h : Geometry.Basic.dot F velocity*Geometry.Basic.sqNorm p =
      Geometry.Basic.dot F p*Geometry.Basic.dot p velocity +
        Geometry.Basic.dot F (quarterTurn p)*Geometry.Basic.dot (quarterTurn p) velocity := by
    dsimp [Geometry.Basic.dot,Geometry.Basic.sqNorm,quarterTurn]
    ring
  simpa only [hp,hr,ht,mul_zero,zero_mul,zero_add,mul_one] using h

theorem actual_virtual_work_zero (hG : DualClosureGoal)
    (w : Edge → ℝ) (direction : Fin 2) :
    (∑ v : Node, Geometry.Basic.dot (DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes v)
      (sourceVelocity direction v)) = 0 := by
  have hc := actual_contacts_of_dual_closure hG
  unfold DiskCovering.N11.Root.RootAdapter11.force
  rw [force_work_identity]
  apply Finset.sum_eq_zero
  intro e he
  have h := rods_virtual_work_of_contacts hc actual_node_binding direction e
  dsimp [weightedForce,Geometry.Basic.dot,vsmul] at *
  linear_combination w e*h

theorem source_rods_squared (hG : DualClosureGoal) (e : Edge) :
    DiskCovering.sqDist (scalarSourceNodes (edges e).1)
      (scalarSourceNodes (edges e).2) = radius^2 := by
  have hc := actual_contacts_of_dual_closure hG
  have h := congrArg TrivSqZeroExt.fst (hc.1 0 e)
  rw [← actual_node_binding 0 (edges e).1,← actual_node_binding 0 (edges e).2]
  simpa [value,Lower.Exact.QuadraticContact.sqDist,DiskCovering.sqDist] using h

theorem source_anchor_norm (hG : DualClosureGoal) (i : Anchor) :
    Geometry.Basic.sqNorm (scalarSourceNodes (anchorNode i)) = 1 := by
  have hc := actual_contacts_of_dual_closure hG
  have h := congrArg TrivSqZeroExt.fst (hc.2 0 i)
  rw [← actual_node_binding 0 (anchorNode i)]
  simpa [value,Lower.Exact.QuadraticContact.sqNorm,Geometry.Basic.sqNorm] using h

theorem anchor_work_zero (hG : DualClosureGoal)
    (w : Edge → ℝ) (direction : Fin 2) (i : Anchor)
    (ht : Geometry.Basic.dot (DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes (anchorNode i))
      (quarterTurn (scalarSourceNodes (anchorNode i))) = 0) :
    Geometry.Basic.dot (DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes (anchorNode i))
      (sourceVelocity direction (anchorNode i)) = 0 := by
  exact work_zero_of_tangent _ _ _ (source_anchor_norm hG i)
    (anchors_virtual_work_of_contacts (actual_contacts_of_dual_closure hG)
      actual_node_binding direction i) ht

/-- These four values depend only on the two axial centers b-2x and b.
No reflection or square-root tangent survives in the final coefficients. -/
theorem axis_velocities (direction : Fin 2) :
    sourceVelocity direction 9 =
      (if direction = 0 then -2*radius*candidateParameters.x
       else radius*candidateParameters.b,0) ∧
    sourceVelocity direction 10 =
      (if direction = 0 then 0 else radius*candidateParameters.b,0) := by
  have h09 : sourceVelocity 0 9 = (-2*radius*candidateParameters.x,0) := by
    rw [sourceVelocity_scale,actual_c0_velocity_x]
    apply Prod.ext <;> dsimp [Geometry.Basic.vsmul] <;> ring
  have h19 : sourceVelocity 1 9 = (radius*candidateParameters.b,0) := by
    rw [sourceVelocity_scale,actual_c0_velocity_b]
    apply Prod.ext <;> simp [Geometry.Basic.vsmul]
  have h010 : sourceVelocity 0 10 = (0,0) := by
    rw [sourceVelocity_scale,actual_c1_velocity_x]
    simp [Geometry.Basic.vsmul]
  have h110 : sourceVelocity 1 10 = (radius*candidateParameters.b,0) := by
    rw [sourceVelocity_scale,actual_c1_velocity_b]
    apply Prod.ext <;> simp [Geometry.Basic.vsmul]
  constructor
  · fin_cases direction <;> simp [h09,h19]
  · fin_cases direction <;> simp [h010,h110]

/-- Before this lemma, the 23-system/symmetry adapter supplies exactly the
four indicated assumptions. The two missing x-forces are consequences. -/
theorem recover_omitted_forces (hG : DualClosureGoal) (w : Edge → ℝ)
    (hfree : ∀ v : Node, v ∉ anchorSet → v ≠ 9 → v ≠ 10 →
      DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes v = (0,0))
    (htangent : ∀ i : Anchor,
      Geometry.Basic.dot (DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes (anchorNode i))
        (quarterTurn (scalarSourceNodes (anchorNode i))) = 0)
    (haxis9 : (DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes 9).2 = 0)
    (haxis10 : (DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes 10).2 = 0) :
    DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes 9 = (0,0) ∧
      DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes 10 = (0,0) := by
  let F : Node → Point := DiskCovering.N11.Root.RootAdapter11.force w scalarSourceNodes
  have hz (direction : Fin 2) (v : Node) (h9 : v ≠ 9) (h10 : v ≠ 10) :
      Geometry.Basic.dot (F v) (sourceVelocity direction v) = 0 := by
    by_cases ha : v ∈ anchorSet
    · let i : Anchor := ⟨v.val,(mem_anchorSet_iff v).mp ha⟩
      have hi : anchorNode i = v := Fin.ext rfl
      rw [← hi]
      exact anchor_work_zero hG w direction i (htangent i)
    · rw [show F v = (0,0) from hfree v ha h9 h10]
      simp [Geometry.Basic.dot]
  have hs (direction : Fin 2) :
      Geometry.Basic.dot (F 9) (sourceVelocity direction 9) +
        Geometry.Basic.dot (F 10) (sourceVelocity direction 10) = 0 := by
    have hsum :
        (∑ v : Node, Geometry.Basic.dot (F v) (sourceVelocity direction v)) =
          Geometry.Basic.dot (F 9) (sourceVelocity direction 9) +
            Geometry.Basic.dot (F 10) (sourceVelocity direction 10) := by
      calc
        _ = ∑ v ∈ ({9,10} : Finset Node),
            Geometry.Basic.dot (F v) (sourceVelocity direction v) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro v hv hn
              have hnot : v ≠ (9 : Node) ∧ v ≠ (10 : Node) := by simpa using hn
              exact hz direction v hnot.1 hnot.2
        _ = _ := by simp
    rw [← hsum]
    exact actual_virtual_work_zero hG w direction
  have h0 := hs 0
  have h1 := hs 1
  rw [(axis_velocities 0).1,(axis_velocities 0).2] at h0
  rw [(axis_velocities 1).1,(axis_velocities 1).2] at h1
  norm_num at h0 h1
  have hworkX : (-2*radius*candidateParameters.x)*(F 9).1 = 0 := by
    dsimp [Geometry.Basic.dot] at h0
    nlinarith only [h0]
  have hworkB : (radius*candidateParameters.b)*((F 9).1+(F 10).1) = 0 := by
    dsimp [Geometry.Basic.dot] at h1
    nlinarith only [h1]
  have hp := DiskCovering.N11.Root.RootCertificate11.primaryEnclosures_of_check
    DiskCovering.N11.Root.RootCertificate11.actual DiskCovering.N11.Root.RootCertificate11.actual_check
  have hx : candidateParameters.x ≠ 0 := by linarith [hp.x_bounds.1]
  have hb : candidateParameters.b ≠ 0 := by linarith [hp.b_bounds.1]
  have hcX : -2*radius*candidateParameters.x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) radius_positive.ne') hx
  have hcB : radius*candidateParameters.b ≠ 0 := mul_ne_zero radius_positive.ne' hb
  have hFx : (F 9).1 = 0 := (mul_eq_zero.mp hworkX).resolve_left hcX
  have hFsum : (F 9).1+(F 10).1 = 0 := (mul_eq_zero.mp hworkB).resolve_left hcB
  have hGx : (F 10).1 = 0 := by simpa [hFx] using hFsum
  exact ⟨Prod.ext hFx haxis9,Prod.ext hGx haxis10⟩


end
end DiskCovering.N11.Root.RootVirtualWork11
