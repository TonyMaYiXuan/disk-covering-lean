module

public import DiskCovering.N27.Lower.Residual.PhaseBatch
public import DiskCovering.N27.Lower.Residual.ProjectionCover

@[expose] public section

/-! Selecting a CLOSED source piece keeps the original coordinate vector.
This supplies the missing pointwise bridge from a projection partition to
the same actual source placement; no fresh angle vector or witness is chosen. -/
namespace DiskCovering.N27.Residual.CompoundPhaseBatch
open PhaseLeaf ProjectionCover

noncomputable section

/-- A checked closed tree selects a leaf at exactly the supplied x. -/
theorem exists_checked_leaf {n q : ℕ} {Source Network : Type*} [DecidableEq Network]
    (V : Fin q → QVec n) (base : Network) (networkOf : Source → Network)
    (leafCheck : Box q → Source → Bool) (tree : Tree q Source) (box : Box q)
    (x : RVec n) (checked : tree.check base networkOf leafCheck box = true)
    (hx : Domain V box x) :
    ∃ leafBox source, networkOf source = base ∧ leafCheck leafBox source = true ∧
      Domain V leafBox x := by
  classical
  by_contra hnone
  apply Tree.check_sound V base networkOf leafCheck (fun y => y=x) ?_
    tree box x checked hx rfl
  intro leafBox source hnetwork hcheck y hy heq
  subst y
  exact hnone ⟨leafBox, source, hnetwork, hcheck, hy⟩

theorem upper_cut {n : ℕ} (V : QVec n) (a b : Fin (n+1)) (upper : ℚ)
    (hV : V = SourcePhysical.frequency (a,b)) (x : RVec n)
    (h : dotR V x ≤ (upper : ℝ)) :
    (⟨a,b,upper⟩ : PhaseDifference.Difference (n+1)).Holds (SourcePhysical.turns x) := by
  simpa only [hV, SourcePhysical.frequency_dot, PhaseDifference.Difference.Holds] using h

/-- The right branch is closed and reverses BOTH endpoints and the sign. -/
theorem lower_cut {n : ℕ} (V : QVec n) (a b : Fin (n+1)) (lower : ℚ)
    (hV : V = SourcePhysical.frequency (a,b)) (x : RVec n)
    (h : (lower : ℝ) ≤ dotR V x) :
    (⟨b,a,-lower⟩ : PhaseDifference.Difference (n+1)).Holds (SourcePhysical.turns x) := by
  rw [hV, SourcePhysical.frequency_dot] at h
  change SourcePhysical.turns x a-SourcePhysical.turns x b ≤ ((-lower : ℚ) : ℝ)
  rw [Rat.cast_neg]
  linarith



end
end DiskCovering.N27.Residual.CompoundPhaseBatch
