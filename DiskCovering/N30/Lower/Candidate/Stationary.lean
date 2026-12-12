module

public import DiskCovering.N30.Lower.Candidate.Reference
public import DiskCovering.N30.Lower.Candidate.Perturbation
public import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique
public import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.N30.Lower.Candidate.Reference
meta import DiskCovering.N30.Lower.Candidate.Perturbation
meta import DiskCovering.Energy.Harmonic.HarmonicEdgeUnique
meta import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Stress
open Root (radius)
open Energy.Harmonic (harmonic_edge_difference_unique targetVarianceGap targetVarianceGap_zero_of_contacts)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Basic (cross dot sqNorm vsmul vsub)

open scoped BigOperators

noncomputable section

def anchorVertex (j : Anchor) : Node := contactNode (Fin.natAdd 24 j)

theorem label_checks :
    (∀ u v : Node, anchorFirst u = anchorFirst v ↔ u=v) ∧
    (∀ v : Node, v ∉ anchors → ∃ i : Free, anchorFirst v=Fin.natAdd 16 i) ∧
    (∀ v : Node, v ∈ anchors → ∃ j : Anchor, v=anchorVertex j) ∧
    (∀ j : Anchor, anchorFirst (anchorVertex j) = Fin.castAdd 54 j) := by native_decide

theorem full_reorder (T : Matrix Free Anchor ℝ) (v : Node) (j : Anchor) :
    full T v j = Energy.Harmonic.DirichletResponse.fullResponse T (anchorFirst v) j := by
  by_cases h : v.val<54
  · let i : Free := ⟨v.val,h⟩
    have hh : anchorFirst v = Fin.natAdd 16 i := by
      apply Fin.ext
      simp [anchorFirst,i,show ¬54≤v.val by omega]
    simp only [full,dite_eq_left h,hh,Energy.Harmonic.DirichletResponse.fullResponse,Fin.addCases_right,i]
  · let i : Anchor := ⟨v.val-54,by omega⟩
    have hh : anchorFirst v = Fin.castAdd 54 i := by
      apply Fin.ext
      simp [anchorFirst,i,show 54≤v.val by omega]
    have hj : v.val=54+j.val ↔ i=j := by rw [Fin.ext_iff]; dsimp [i]; omega
    simp only [full,dite_eq_right h,hh,Energy.Harmonic.DirichletResponse.fullResponse,Fin.addCases_left,hj]

def responseAt (θ : Anchor → ℝ) := Energy.Harmonic.HarmonicFourier.realization (full trueResponse) θ

theorem response_reorder (θ : Anchor → ℝ) (v : Node) :
    responseAt θ v = Energy.Harmonic.DirichletResponse.realization trueResponse θ (anchorFirst v) := by
  simp only [responseAt,Energy.Harmonic.HarmonicFourier.realization,Energy.Harmonic.HarmonicFourier.point,Energy.Harmonic.DirichletResponse.realization,full_reorder]

theorem response_harmonic (θ : Anchor → ℝ) (v : Node) (hv : v ∉ anchors) :
    divergence (fun e => (rod e).1) (fun e => (rod e).2)
      (weightedForce rod rootWeight (responseAt θ)) v = (0,0) := by
  obtain ⟨i,hi⟩ := label_checks.2.1 v hv
  have hh := Energy.Harmonic.DirichletResponse.response_balance graph rootWeight trueResponse true_response_equation θ i
  rw [← hi] at hh
  simpa only [graph,divergence,scalarDivergence,weightedForce,label_checks.1,← response_reorder] using hh

theorem response_anchor (θ : Anchor → ℝ) (j : Anchor) :
    responseAt θ (anchorVertex j)=(Real.cos (θ j),Real.sin (θ j)) := by
  rw [response_reorder,label_checks.2.2.2,Energy.Harmonic.DirichletResponse.realization_anchor]

def rootTurns (j : Anchor) := Classical.choose (Geometry.UnitDiskVoronoi.exists_boundary_turn_param (anchor_unit j))
def rootAngles (j : Anchor) : ℝ := 2*Real.pi*rootTurns j

theorem reference_circle (j : Anchor) :
    (Real.cos (rootAngles j),Real.sin (rootAngles j)) = reference (anchorVertex j) :=
  (Classical.choose_spec (Geometry.UnitDiskVoronoi.exists_boundary_turn_param (anchor_unit j))).2

variable (θ : Anchor → ℝ) (hθ : ∀ j, (Real.cos (θ j), Real.sin (θ j)) = reference (anchorVertex j))

include hθ in
theorem edge_eq_of_circle (e : Rod) :
    vsub (responseAt θ (rod e).1) (responseAt θ (rod e).2) =
    vsub (reference (rod e).1) (reference (rod e).2) := by
  apply harmonic_edge_difference_unique rod rootWeight _ _ anchors (fun a => (rootWeight_bound a).1)
  · intro v hv
    obtain ⟨j,rfl⟩ := label_checks.2.2.1 v hv
    exact (response_anchor θ j).trans (hθ j)
  · exact response_harmonic θ
  · exact free_force_zero

include hθ in
theorem contact_of_circle (e : Rod) :
    sqDist (responseAt θ (rod e).1) (responseAt θ (rod e).2) = radius^2 := by
  change sqNorm (vsub _ _) = _
  rw [edge_eq_of_circle θ hθ]
  exact rod_contact e

include hθ in
theorem gap_zero_of_circle : targetVarianceGap rod rootWeight (responseAt θ) radius (3/20) = 0 :=
  targetVarianceGap_zero_of_contacts rod rootWeight _ _ _ rootWeight_sum (contact_of_circle θ hθ)

theorem anchor_velocity_of_circle (h : Anchor → ℝ) (j : Anchor) :
    Energy.Harmonic.HarmonicFourier.velocity (full trueResponse) θ h (anchorVertex j) =
      (h j*(-Real.sin (θ j)),h j*Real.cos (θ j)) := by
  simpa only [Energy.Harmonic.HarmonicFourier.velocity,full_reorder,label_checks.2.2.2] using
    (Energy.Harmonic.HarmonicFourier.fullResponse_anchor_velocity trueResponse θ h j)

include hθ in
theorem stationary_of_circle (h : Anchor → ℝ) :
    HasDerivAt (fun s => targetVarianceGap rod rootWeight
      (responseAt (Energy.Analytic.CosinePolynomial.line θ h s)) radius (3/20)) 0 0 := by
  apply Energy.Harmonic.HarmonicFourier.targetVariance_line_zero_deriv _ _ _ _ _ _ _ (contact_of_circle θ hθ)
  intro v
  have he : weightedForce rod rootWeight (responseAt θ) = localForce := by
    funext e
    exact congrArg (vsmul (rootWeight e)) (edge_eq_of_circle θ hθ e)
  change dot (divergence (fun e => (rod e).1) (fun e => (rod e).2)
    (weightedForce rod rootWeight (responseAt θ)) v) _ = 0
  rw [he]
  change dot (nodalForce v) _ = 0
  by_cases hv : v ∈ anchors
  · obtain ⟨j,rfl⟩ := label_checks.2.2.1 v hv
    rw [anchor_velocity_of_circle θ,Energy.Harmonic.HarmonicFourier.dot_tangent]
    have hr := anchor_radial j
    change cross (reference (anchorVertex j)) (nodalForce (anchorVertex j)) = 0 at hr
    rw [← hθ] at hr
    change Real.cos (θ j)*(nodalForce (anchorVertex j)).2 -
      Real.sin (θ j)*(nodalForce (anchorVertex j)).1=0 at hr
    rw [hr,mul_zero]
  · rw [free_force_zero v hv]
    simp [dot]

include hθ in
theorem fourier_stationary_of_circle (h : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.first Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs θ h = 0 := by
  let c := ((3/20 : ℝ)-1)*radius^2
  have hf := (Energy.Analytic.CosinePolynomial.evaluate_line_deriv Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs
    θ h 0).add_const c
  simp only [Energy.Analytic.CosinePolynomial.line_zero] at hf
  have hz := stationary_of_circle θ hθ h
  simp only [responseAt,variance_fourier] at hz
  exact hf.unique hz

theorem root_edge_eq (e : Rod) :
    vsub (responseAt rootAngles (rod e).1) (responseAt rootAngles (rod e).2) =
    vsub (reference (rod e).1) (reference (rod e).2) := edge_eq_of_circle rootAngles reference_circle e

theorem root_rod_contact (e : Rod) : sqDist (responseAt rootAngles (rod e).1) (responseAt rootAngles (rod e).2)=radius^2 :=
  contact_of_circle rootAngles reference_circle e

theorem root_gap_zero : targetVarianceGap rod rootWeight (responseAt rootAngles) radius (3/20)=0 :=
  gap_zero_of_circle rootAngles reference_circle

theorem root_gap_stationary (h : Anchor → ℝ) : HasDerivAt (fun s =>
    targetVarianceGap rod rootWeight (responseAt (Energy.Analytic.CosinePolynomial.line rootAngles h s)) radius (3/20)) 0 0 :=
  stationary_of_circle rootAngles reference_circle h

theorem fourier_stationary (h : Anchor → ℝ) :
    Energy.Analytic.CosinePolynomial.first Energy.Harmonic.HarmonicFourier.rawFrequencyReal exactCoeffs rootAngles h=0 :=
  fourier_stationary_of_circle rootAngles reference_circle h

end
end DiskCovering.N30.Lower.Candidate.Stress
