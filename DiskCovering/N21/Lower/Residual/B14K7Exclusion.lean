module

public import DiskCovering.N21.Lower.Residual.B14SharedResponse
meta import DiskCovering.N21.Lower.Residual.B14SharedResponse
public import DiskCovering.N21.Lower.Classification.GuardWords
meta import DiskCovering.N21.Lower.Classification.GuardWords

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.B14K7Exclusion

open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B14K7Data B14RoleChecks.B14K7Data

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem input_shape : wordCodes.size = 4950 ∧ innerFaces.size = 4 ∧
    sourceWeights.size = 4 ∧ assignments.size = 4 ∧
    responseIndices.size = 4 ∧ roleResponses.size = 854 ∧
    (∀ g : Fin 4, (assignments.getD g.val #[]).size = 4950) ∧
    (∀ g : Fin 4, (responseIndices.getD g.val #[]).size = 4950) := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inner_labels_in_range : ∀ (g : Fin 4) (f : Fin 5) (h : Fin 3),
    (((innerFaces.getD g.val #[]).getD f.val #[]).getD h.val 0) < 7 := by
  native_decide

/-- Reduction modulo seven in the executable lookup does not change any
original face label. This gate binds every actual table entry first. -/
theorem inner_labels_unchanged (g : Fin 4) (f : Fin 5) (h : Fin 3) :
    (innerVertex g f.val h.val).val =
      (((innerFaces.getD g.val #[]).getD f.val #[]).getD h.val 0) := by
  exact Nat.mod_eq_of_lt (inner_labels_in_range g f h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem words_complete : ∀ w : Fin 7 → Fin 5,
    (∑ i, (w i).val) = 14 →
    6 ≤ (Finset.univ.filter (fun i => 0 < (w i).val)).card →
    ∃ j : Fin 4950, ∀ i, steps j i = (w i).val := by
  intro w hs hp
  exact Classification.GuardWords.B14Seven.complete (fun i=>(w i).val)
    (fun i=>(w i).isLt) ⟨hs,hp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem words_valid : ∀ j : Fin 4950,
    (∑ i, steps j i) = 14 ∧ (∀ i, steps j i < 5) ∧
    6 ≤ (Finset.univ.filter (fun i => 0 < steps j i)).card := by
  native_decide

theorem kernels_words_complete (g : Fin 4) (w : Fin 4950) :
    ∃ j : Fin 19800, kernel j = g ∧ word j = w := by
  refine ⟨⟨g.val * 4950 + w.val,by omega⟩,?_,?_⟩
  · apply Fin.ext
    simp only [kernel]
    omega
  · apply Fin.ext
    simp only [word]
    omega

theorem not_realizable (j : Fin 19800) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hcap : ∀ i, x i ≤ (DiskCovering.N21.Lower.Residual.CappedMatrix.cap : ℝ))
    (hs : ∑ i, x i = 1) (z : Fin 47 → Point) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (DiskCovering.N21.Lower.Residual.B14Common.U : ℝ))
    (hanchor : ∀ k,
      sqDist (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1))
        (z (anchor (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2))
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ ρ ^ 2) :
    False := by
  cases hj : DiskCovering.N21.Lower.Residual.B14SharedResponse.uses j with
  | true => exact DiskCovering.N21.Lower.Residual.B14SharedResponse.not_realizable j hj x hx hs z ρ hρ hsmall hanchor hrods
  | false =>
    exact DiskCovering.N21.Lower.Residual.B14SharedResponse.not_realizable_capped j x hx hcap hs z ρ hρ hsmall hanchor hrods

end DiskCovering.N21.Lower.Residual.B14K7Exclusion
