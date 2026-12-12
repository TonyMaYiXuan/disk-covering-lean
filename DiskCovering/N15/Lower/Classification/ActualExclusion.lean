module

public import DiskCovering.Proof.Optimality
public import DiskCovering.N15.Lower.Classification.NormalForm
public import DiskCovering.N15.Lower.Classification.GlobalLower
public import DiskCovering.N15.Lower.Classification.Census.Reduction
public import DiskCovering.N15.Lower.Candidate.Exclusion

@[expose] public section

/-! Close the actual strict-cover chain with the literal census and the
original 148-coordinate candidate.  The finite geometric realization uses
the original center labels, actual face witnesses and a single isometry.
No normal form, residual certificate result or rigidity premise is an
input of the exclusion theorem. -/

namespace DiskCovering.N15.Lower.Classification
open Root (rootRadius)
open DiskCovering.Proof (NoStrictCover)

theorem actual_boundary_excludes {ρ : ℝ} (D : ActualBoundaryData ρ)
    (hρ : ρ < radius) : False := by
  have hmajor : ρ < radiusMajorant := hρ.trans radius_lt_majorant
  obtain ⟨N⟩ := D.combinatorialNormalForm_exists hmajor
  obtain ⟨u,p,hreal⟩ := Census.candidate_of_parameters N.B N.parameters
    N.parameters_valid (N.angularRealization hmajor) hmajor.le
  apply DiskCovering.N15.Lower.Candidate.candidate_excludes Root.rootPoint Root.rootPoint_spec hreal
  simpa only [radius, Root.radius,rootRadius] using hρ

/-- The geometric obligation exported by `ActualReduction` is discharged
by the same-cover classification and the two actual finite checkers. -/
theorem actual_winding_core_exclusion : WindingCoreExclusion := by
  intro ρ D hρ _
  exact actual_boundary_excludes D hρ

/-- Global lower bound on arbitrary fifteen-disk covers. -/
theorem actual_no_strict_cover : NoStrictCover 15 radius :=
  no_strict_cover_of_winding_core_exclusion actual_winding_core_exclusion

end DiskCovering.N15.Lower.Classification
