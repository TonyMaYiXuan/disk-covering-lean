module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusActual
public import DiskCovering.N21.Lower.Classification.ResidualBranches
public import DiskCovering.N21.Lower.Classification.B13WheelActualNormal
public import DiskCovering.N21.Lower.Classification.B14SixActual

@[expose] public section

/-!
The complete actual B12/B13/B14 classification.  All annuli, word ranges,
inner kernels, complete wheels, true ears, source faces and owner frames
are constructed here or by the called actual-cover providers.  The only
inputs are the original normalized strict competitor and its actual
angular cycle, with the stated coarse radius bound and boundary count.
-/

namespace DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle

noncomputable section
variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R≤(upperRadius : ℝ))

include C hR

/-- All B12 covers, including the analytic eight-wheel and genuine ear
alternatives, are excluded. -/
theorem b12_impossible (hB : D.B=12) : False :=
  C.b12_residual_impossible hR hB (C.actual_mixed_annulus hR (Or.inl hB))

/-- Every B13 branch has the sharp same-root lower bound.  Noncandidate
branches are impossible; the surviving complete wheel is transported
to the original same-root 68-rod energy on its entire angular domain. -/
theorem b13_radius_le (hB : D.B=13) : radius≤D.rho := by
  rcases C.b13_resource_pairs hR hB with ⟨hk,hK⟩ | ⟨hk,hK⟩
  · rcases C.b13_seven_complete_wheel_or_inner_ear hR hB hk with hw | he
    · obtain ⟨W⟩ := hw
      exact W.b13_radius_le hR hB hk
    · obtain ⟨E⟩ := he
      exact False.elim (C.b13_ear_residual_impossible hR hB hk
        (C.actual_mixed_annulus hR (Or.inr (Or.inl hB))) E)
  · exact False.elim (C.b13_eight_residual_impossible hR hB hk
      (C.actual_mixed_annulus hR (Or.inr (Or.inl hB))))

/-- Every B14 cover lies in either the actual six-wheel branch or one of
the four complete seven-cycle kernels; both have complete exclusions. -/
theorem b14_impossible (hB : D.B=14) : False := by
  rcases C.b14_resource_pairs hR hB with ⟨hk,hK⟩ | ⟨hk,hK⟩
  · exact C.b14_six_impossible hR hB hk
  · exact C.b14_seven_residual_impossible hR hB hk
      (C.actual_mixed_annulus hR (Or.inr (Or.inr hB)))

end
end DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle
