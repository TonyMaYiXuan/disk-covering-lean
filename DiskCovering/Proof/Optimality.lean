module

public import DiskCovering.Proof.StrictCompetitor

@[expose] public section

namespace DiskCovering.Proof

/-- Assemble the actual covering and the exclusion of strict competitors
at the same radius. The lower-bound provider only concerns the original
covering predicate, so it is independent of the upper construction. -/
theorem optimalRadius_eq_of_cover_of_no_strict_cover {n : ℕ} {r : ℝ}
    {centers : Fin n → Point} (upper : covers n centers r)
    (lower : NoStrictCover n r) : optimalRadius n = r :=
  optimalRadius_eq_of_feasible_of_lower_bound ⟨centers, upper⟩
    (fun _ h => lower_bound_of_no_strict_cover lower h)

end DiskCovering.Proof
